module

public import Veir.Data.LLVM.Byte.Basic
public import Veir.Data.LLVM.Float
public import Veir.Data.LLVM.Ptr
public import Veir.Data.RISCV.Reg.Basic
public import Veir.IR.Attribute
public import Veir.IR.Basic

public section

namespace Veir

/--
  The type-erased representation of a value used by interpretation and
  compile-time evaluation.
-/
inductive RuntimeValue where
| int (bitwidth : Nat) (value : Data.LLVM.Int bitwidth)
| byte (bitwidth : Nat) (value : Data.LLVM.Byte bitwidth)
| float (type : FloatType) (value : Data.LLVM.Float type.format)
| addr (value : Data.LLVM.Ptr)
| reg (value : Data.RISCV.Reg)
/-- A canonical natural-number representative in the field identified by `fieldType`. -/
| felt (fieldType : FeltType) (value : Nat)
/--
  A vector of integers of width `bitwidth`, one per lane, each of which is
  poison independently of the others.
-/
| vec (bitwidth : Nat) (lanes : Array (Data.LLVM.Int bitwidth))
| ioAddr (id : Nat)
/--
  A ranked tensor: static shape together with elements flattened in row-major
  order. Well-formed values satisfy `elems.size = ty.numElements` for the matching `TensorType` `ty`.
  The IR type still carries shape for typing; the value stores it so later
  ops (e.g. extract/insert) can use it without operand types.
-/
| tensor (shape : Array Nat) (elems : Array RuntimeValue)
/--
  A record: one value for each member of the record type, in the order in which the type lists
  its members. The member names and types belong to the type, not to the value.
-/
| record (members : Array RuntimeValue)
deriving Inhabited, BEq

def RuntimeValue.decEq (a b : RuntimeValue) : Decidable (a = b) := by
  cases a <;> cases b
  all_goals simp only [reduceCtorEq, RuntimeValue.int.injEq, RuntimeValue.byte.injEq,
    RuntimeValue.float.injEq, RuntimeValue.addr.injEq, RuntimeValue.reg.injEq,
    RuntimeValue.felt.injEq, RuntimeValue.vec.injEq, RuntimeValue.ioAddr.injEq,
    RuntimeValue.tensor.injEq, RuntimeValue.record.injEq]
  case int.int w x w' y | byte.byte w x w' y | float.float w x w' y | vec.vec w x w' y =>
    by_cases h : w = w'
    · subst w'; simp only [true_and, heq_eq_eq]; infer_instance
    · exact isFalse (by simp [h])
  case tensor.tensor s xs s' ys =>
    by_cases hs : s = s'
    · subst hs
      simp only [true_and]
      exact Array.instDecidabelEq' xs ys (fun x y _ _ => RuntimeValue.decEq x y)
    · exact isFalse (by simp [hs])
  case record.record xs ys =>
    exact Array.instDecidabelEq' xs ys (fun x y _ _ => RuntimeValue.decEq x y)
  all_goals infer_instance
termination_by a

instance : DecidableEq RuntimeValue := RuntimeValue.decEq

def RuntimeValue.toString : RuntimeValue → String
  | .int _ val => ToString.toString val
  | .byte _ val => ToString.toString val
  | .float _ val => ToString.toString val
  | .addr val => ToString.toString val
  | .reg val => ToString.toString val
  | .felt fieldType val => s!"{val} : {fieldType}"
  | .vec _ lanes => "<" ++ ", ".intercalate (lanes.toList.map ToString.toString) ++ ">"
  | .ioAddr id => s!"ioAddr({id})"
  | .tensor shape elems =>
    let shapeStr := "x".intercalate (shape.toList.map Nat.repr)
    let elemsStr := ",".intercalate (elems.map RuntimeValue.toString).toList
    s!"tensor<{shapeStr}>[{elemsStr}]"
  | .record members =>
    "{" ++ ",".intercalate (members.map RuntimeValue.toString).toList ++ "}"
termination_by v => v

instance : ToString RuntimeValue where
  toString := RuntimeValue.toString

/--
  Whether a runtime value is wholly poison. A `byte` is wholly poison when
  every one of its bits is, and a vector when every one of its lanes is,
  matching the value that `getPoisonForType` constructs.
-/
def RuntimeValue.isPoison : RuntimeValue → Bool
  | .int _ .poison => true
  | .byte width value => value.poison == BitVec.allOnes width
  | .float _ .poison => true
  | .addr .poison => true
  | .vec _ lanes => lanes.all (· matches .poison)
  | _ => false

/--
  The number of lanes of a vector.
  Currently, this is only defined for one-dimensional vectors of integers:
  for scalable vectors it corresponds to `vscale` multiplied by the vector's length,
  otherwise it corresponds to the length itself.
-/
def RuntimeValue.vectorLanes? (type : VectorType) (vscale : Nat) : Option (Nat × Nat) :=
  match type.elementType, type.shape with
  | .integerType intTy, #[n] =>
    some (intTy.bitwidth, if type.isScalable then vscale * n else n)
  | _, _ => none

/--
  Whether a vector of `lanes` integers of width `bitwidth` is a value of the
  vector type `type`. A scalable vector holds a positive multiple of its length,
  as `vscale` is not known here.
-/
def RuntimeValue.vecConforms (bitwidth lanes : Nat) (type : VectorType) : Bool :=
  match type.elementType, type.shape with
  | .integerType intTy, #[n] =>
    intTy.bitwidth == bitwidth &&
      if type.isScalable then n != 0 && lanes != 0 && lanes % n == 0 else lanes == n
  | _, _ => false

/--
  The wholly-poisoned `RuntimeValue` of type `ty`, for the types that have one.
  Used to materialize a result for an operation whose evaluation triggers UB.
-/
def RuntimeValue.getPoisonForType (ty : TypeAttr) : Option RuntimeValue :=
  match ty.val with
  | .integerType intTy => some (.int intTy.bitwidth .poison)
  | .byteType byteTy => some (.byte byteTy.bitwidth Data.LLVM.Byte.allPoison)
  | .floatType floatTy => some (.float floatTy .poison)
  | .llvmPointerType _ => some (.addr .poison)
  | .vectorType vecTy =>
    /- The lane count of a scalable vector depends on `vscale`, unknown here. -/
    if vecTy.isScalable then none else do
    let (bitwidth, lanes) ← RuntimeValue.vectorLanes? vecTy 1
    some (.vec bitwidth (Array.replicate lanes .poison))
  | _ => none

/--
  A tensor filled with `elemPoison`, sized for `ty`.
  This is the runtime meaning of `tensor.empty` when the element type has poison.
-/
@[expose]
def RuntimeValue.emptyTensor (ty : TensorType) (elemPoison : RuntimeValue) : RuntimeValue :=
  .tensor ty.shape (Array.replicate ty.numElements elemPoison)

/--
  How the control flow should proceed after interpreting a terminator.
  - `return` indicates that the current block should return with the given values.
  - `branch` indicates that the interpreter should jump to another block
-/
inductive ControlFlowAction where
  | return (vals : Array RuntimeValue)
  | branch (vals : Array RuntimeValue) (dest : BlockPtr)

end Veir
