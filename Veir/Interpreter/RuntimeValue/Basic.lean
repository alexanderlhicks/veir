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
    RuntimeValue.felt.injEq, RuntimeValue.tensor.injEq, RuntimeValue.record.injEq]
  case int.int w x w' y | byte.byte w x w' y | float.float w x w' y =>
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
  Whether a runtime value is wholly poison. An integer, a float and a pointer are wholly poison
  when they are poison. A `byte` is wholly poison when every one of its bits is. A tensor is wholly
  poison when every element is, and a record when every member is. So a tensor without elements
  and a record without members are wholly poison. The result is `false` for every other value,
  which includes every register and every field element. The value that `getPoisonForType`
  gives for a type is wholly poison.
-/
def RuntimeValue.isPoison : RuntimeValue → Bool
  | .int _ .poison => true
  | .byte width value => value.poison == BitVec.allOnes width
  | .float _ .poison => true
  | .addr .poison => true
  | .tensor _ elems => elems.all isPoison
  | .record members => members.all isPoison
  | _ => false
termination_by v => v

/--
  A tensor filled with `elemPoison`, sized for `ty`.
  This is the runtime meaning of `tensor.empty` when the element type has poison.
-/
@[expose]
def RuntimeValue.emptyTensor (ty : TensorType) (elemPoison : RuntimeValue) : RuntimeValue :=
  .tensor ty.shape (Array.replicate ty.numElements elemPoison)

/--
  The poison value of the type `ty`, which is wholly poison.
  - An integer, float or LLVM pointer type gives its poison value, and a byte type the byte whose
    every bit is poison.
  - An LLVM struct type gives the record of the poison values of its member types, in body order.
  - A type with a tensor layout (`Attribute.tensorLayout?`) gives `emptyTensor layout p`, where `p`
    is the poison value of the element type.

  The result is `none` if an entry of the struct body or the element attribute of the layout is not
  a type or has no poison value. It is also `none` for every other type, which includes vector,
  index, `mod_arith`, felt and register types.
-/
def RuntimeValue.getPoisonForType (ty : TypeAttr) : Option RuntimeValue :=
  match _ : ty.val with
  | .integerType intTy => some (.int intTy.bitwidth .poison)
  | .byteType byteTy => some (.byte byteTy.bitwidth Data.LLVM.Byte.allPoison)
  | .floatType floatTy => some (.float floatTy .poison)
  | .llvmPointerType _ => some (.addr .poison)
  | .llvmStructType structType =>
    (structType.body.mapM fun (member : Attribute) =>
      if h : member.isType then getPoisonForType ⟨member, h⟩ else none).map .record
  | type =>
    match _ : type.tensorLayout? with
    | some layout =>
      if h : layout.elementType.isType then
        (getPoisonForType ⟨layout.elementType, h⟩).map (emptyTensor layout)
      else none
    | none => none
termination_by sizeOf ty.val
decreasing_by
  · rw [‹ty.val = _›, Attribute.llvmStructType.sizeOf_spec]
    have := LLVM.StructType.sizeOf_elems_body ‹_ ∈ structType.body›
    omega
  · rw [‹ty.val = type›]
    -- Without the `clear`, dependent elimination fails at `cases layoutType`. The cases name no
    -- layout constructor, so the proof covers every type with a tensor layout.
    clear ‹ty.val = type›
    cases type <;> simp only [Attribute.tensorLayout?, reduceCtorEq, Option.some.injEq] at * <;>
      subst_vars <;> rename_i layoutType <;> cases layoutType <;> grind

/--
  How the control flow should proceed after interpreting a terminator.
  - `return` indicates that the current block should return with the given values.
  - `branch` indicates that the interpreter should jump to another block
-/
inductive ControlFlowAction where
  | return (vals : Array RuntimeValue)
  | branch (vals : Array RuntimeValue) (dest : BlockPtr)

end Veir
