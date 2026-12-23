module

import Veir.Interpreter.Refinement.Lemmas
import Veir.Interfaces.FoldInterfaces
meta import Veir.Interfaces.FoldInterfaces

/-!
# Poison values of types

Tests for the poison value of each type (`RuntimeValue.getPoisonForType`), for wholly poison values
(`RuntimeValue.isPoison`), for the lemmas that relate them to conformance and refinement, for
`llvm.mlir.poison` and the LLVM materializer at aggregate types, and for the overflow intrinsics,
which do not fold when an operand is poison.
-/

public section

namespace Veir

private def i8 (n : Int) : RuntimeValue := .int 8 (.val (BitVec.ofInt 8 n))

private def i32 (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def i1Poison : RuntimeValue := .int 1 .poison

private def i8Poison : RuntimeValue := .int 8 .poison

private def i32Poison : RuntimeValue := .int 32 .poison

private def i1Type : Attribute := .integerType { bitwidth := 1 }

private def i8Type : Attribute := .integerType { bitwidth := 8 }

private def i32Type : Attribute := .integerType { bitwidth := 32 }

/-- `!llvm.array<size x elementType>` -/
private def arrayType (size : Nat) (elementType : Attribute) : TypeAttr :=
  .of LLVM.ArrayType { size := size, type := elementType }

/-- `!llvm.struct<(body)>` -/
private def structType (body : Array Attribute) : TypeAttr :=
  .of LLVM.StructType { name := none, packed := false, body := body }

/-- `tensor<shape x elementType>` -/
private def tensorType (shape : Array Nat) (elementType : Attribute) : TypeAttr :=
  .of TensorType { shape := shape, elementType := elementType }

/-- `!llvm.struct<(i32, !llvm.array<2 x i8>)>` -/
private def pairType : TypeAttr := structType #[i32Type, (arrayType 2 i8Type).val]

/-- `!llvm.struct<(i32, i1)>` -/
private def flagType : TypeAttr := structType #[i32Type, i1Type]

/-- `{i32 poison, i1 poison}` -/
private def flagPoison : RuntimeValue := .record #[i32Poison, i1Poison]

/-- `{i32 poison, [i8 poison, i8 poison]}` -/
private def pairPoison : RuntimeValue := .record #[i32Poison, .tensor #[2] #[i8Poison, i8Poison]]

/-- `{i32 1, [7, 9]}` -/
private def pair : RuntimeValue := .record #[i32 1, .tensor #[2] #[i8 7, i8 9]]

/-- `vector<[2]xi32>` -/
private def scalableVectorType : VectorType :=
  { shape := #[2], elementType := i32Type, scalableDims := #[true] }

private def vectorAttr : Attribute := .vectorType scalableVectorType

private def indexAttr : Attribute := .indexType {}

/-! ## Poison values of types

An LLVM struct type gives the record of the poison values of its member types. A type with a
tensor layout gives the tensor of its shape filled with the poison value of the element type.
Nested aggregates give nested poison values. -/

#guard RuntimeValue.getPoisonForType pairType = some pairPoison
#guard RuntimeValue.getPoisonForType (arrayType 2 flagType.val) =
  some (.tensor #[2] #[flagPoison, flagPoison])
#guard RuntimeValue.getPoisonForType (tensorType #[2, 3] i32Type) =
  some (.tensor #[2, 3] (Array.replicate 6 i32Poison))
#guard RuntimeValue.getPoisonForType (tensorType #[] i32Type) = some (.tensor #[] #[i32Poison])

/-! Aggregates without members or elements have poison values. -/

#guard RuntimeValue.getPoisonForType (arrayType 0 i32Type) = some (.tensor #[0] #[])
#guard RuntimeValue.getPoisonForType (structType #[]) = some (.record #[])
#guard RuntimeValue.getPoisonForType (tensorType #[2, 0] i32Type) = some (.tensor #[2, 0] #[])

/-! A type that has no poison value, and an aggregate with such a member, has none. -/

#guard RuntimeValue.getPoisonForType (structType #[i32Type, vectorAttr]) = none
#guard RuntimeValue.getPoisonForType (structType #[indexAttr, i32Type]) = none
#guard RuntimeValue.getPoisonForType (structType #[i32Type, .feltType default]) = none
#guard RuntimeValue.getPoisonForType (structType #[i32Type, .unitAttr {}]) = none
#guard RuntimeValue.getPoisonForType (arrayType 2 indexAttr) = none
#guard RuntimeValue.getPoisonForType (arrayType 2 (.unitAttr {})) = none
#guard RuntimeValue.getPoisonForType (.of VectorType scalableVectorType) = none

/-! The poison value of each type conforms to it. -/

#guard pairPoison.Conforms pairType
#guard (RuntimeValue.tensor #[2] #[flagPoison, flagPoison]).Conforms (arrayType 2 flagType.val)
#guard (RuntimeValue.tensor #[2, 3] (Array.replicate 6 i32Poison)).Conforms
  (tensorType #[2, 3] i32Type)
#guard (RuntimeValue.tensor #[] #[i32Poison]).Conforms (tensorType #[] i32Type)
#guard (RuntimeValue.tensor #[0] #[]).Conforms (arrayType 0 i32Type)
#guard (RuntimeValue.record #[]).Conforms (structType #[])

/-! ## Wholly poison values

A record or a tensor is wholly poison when every member or element is. Aggregates without
members or elements are wholly poison. -/

#guard pairPoison.isPoison
#guard (RuntimeValue.tensor #[2] #[flagPoison, flagPoison]).isPoison
#guard (RuntimeValue.tensor #[2, 3] (Array.replicate 6 i32Poison)).isPoison
#guard (RuntimeValue.tensor #[] #[i32Poison]).isPoison
#guard (RuntimeValue.record #[]).isPoison
#guard (RuntimeValue.tensor #[0] #[]).isPoison
#guard ¬ (RuntimeValue.record #[i32 1, i32Poison]).isPoison
#guard ¬ (RuntimeValue.tensor #[2] #[i32Poison, i32 1]).isPoison
#guard ¬ (RuntimeValue.record #[i32Poison, .record #[i32Poison, i8 7]]).isPoison
#guard ¬ (RuntimeValue.felt default 0).isPoison

/-! ## Least defined

The poison value of a type is refined by every value of the type. The struct poison is refined by
one defined value of its type, and the struct poison does not refine that value. -/

example (v : RuntimeValue) (hv : v.Conforms pairType) : pairPoison ⊒ v :=
  RuntimeValue.isRefinedBy_of_getPoisonForType_eq_some_of_conforms
    (by simp [pairType, structType, arrayType, i32Type, i8Type, pairPoison, i32Poison, i8Poison,
      Array.replicate_succ]) hv

#guard pair.Conforms pairType

example : pairPoison ⊒ pair := by
  simp [pairPoison, pair, i32Poison, i8Poison, i32, i8, Data.LLVM.Int.isRefinedBy_eq]

example : ¬ (pair ⊒ pairPoison) := by
  simp [pairPoison, pair, i32Poison, i8Poison, i32, i8, Data.LLVM.Int.isRefinedBy_eq]

/-! A record with one defined member is not refined by every value of its type. -/

#guard (RuntimeValue.record #[i32 2, .tensor #[2] #[i8Poison, i8Poison]]).Conforms pairType

example : ¬ (RuntimeValue.record #[i32 1, .tensor #[2] #[i8Poison, i8Poison]] ⊒ .record
    #[i32 2, .tensor #[2] #[i8Poison, i8Poison]]) := by
  simp [i32, i8Poison, Data.LLVM.Int.isRefinedBy_eq]

/-! ## `tensor.empty`

`tensor.empty` returns the poison value of its result type. At an element type that is an LLVM
struct or array type, this is the tensor of the poison records or poison arrays of the element
type. -/

private def tensorEmpty? (ty : TypeAttr) : Option RuntimeValue :=
  match Tensor.interpretOp' .empty () #[ty] #[] #[] with
  | .ok (#[v], none) => some v
  | _ => none

#guard tensorEmpty? (tensorType #[2, 2] i32Type) = RuntimeValue.getPoisonForType
  (tensorType #[2, 2] i32Type)
#guard tensorEmpty? (tensorType #[2, 2] i32Type) =
  some (.tensor #[2, 2] (Array.replicate 4 i32Poison))
#guard tensorEmpty? (tensorType #[2] flagType.val) = RuntimeValue.getPoisonForType
  (tensorType #[2] flagType.val)
#guard tensorEmpty? (tensorType #[2] flagType.val) = some (.tensor #[2] #[flagPoison, flagPoison])
#guard tensorEmpty? (tensorType #[2] (arrayType 2 i8Type).val) = RuntimeValue.getPoisonForType
  (tensorType #[2] (arrayType 2 i8Type).val)
#guard tensorEmpty? (tensorType #[2] (arrayType 2 i8Type).val) =
  some (.tensor #[2] #[.tensor #[2] #[i8Poison, i8Poison], .tensor #[2] #[i8Poison, i8Poison]])

/-! ## `llvm.mlir.poison`

`llvm.mlir.poison` returns the poison value of its result type. At integer, pointer, byte and float
types this is the poison scalar of the type. At a builtin tensor type it is the poison tensor. -/

private def mlirPoison? (ty : TypeAttr) : Option RuntimeValue :=
  match Llvm.interpretOp' .mlir__poison () #[ty] #[] #[] .empty .riscv64 with
  | .ok (#[v], _, none) => some v
  | _ => none

#guard mlirPoison? (.of IntegerType (IntegerType.signless 32)) = some i32Poison
#guard mlirPoison? (.of LLVM.PointerType {}) = some (.addr .poison)
#guard mlirPoison? (.of LLVM.ByteType { bitwidth := 8 }) =
  some (.byte 8 Data.LLVM.Byte.allPoison)
#guard mlirPoison? (.of FloatType { format := .f32 }) = some (.float { format := .f32 } .poison)
#guard mlirPoison? pairType = some pairPoison
#guard mlirPoison? (structType #[]) = some (.record #[])
#guard mlirPoison? (tensorType #[2] i32Type) = some (.tensor #[2] #[i32Poison, i32Poison])
#guard mlirPoison? (structType #[i32Type, vectorAttr]) = none
#guard mlirPoison? (.of IndexType {}) = none

/-! ## Materialization

The poison value of an LLVM struct or array type materializes as `llvm.mlir.poison`. Another value
at such a type, and a value at a builtin tensor type, do not materialize. -/

private def materializesAsPoison (v : RuntimeValue) (ty : TypeAttr) : Bool :=
  match (.llvm .add : OpCode).materializeConstant v ty with
  | some ⟨.llvm .mlir__poison, _⟩ => true
  | _ => false

private def materializes (v : RuntimeValue) (ty : TypeAttr) : Bool :=
  ((.llvm .add : OpCode).materializeConstant v ty).isSome

#guard materializesAsPoison pairPoison pairType
#guard materializesAsPoison flagPoison flagType
#guard materializesAsPoison (.record #[]) (structType #[])
#guard materializesAsPoison (.tensor #[2] #[i8Poison, i8Poison]) (arrayType 2 i8Type)
#guard ¬ materializes (.record #[i32 1, .tensor #[2] #[i8Poison, i8Poison]]) pairType
#guard ¬ materializes flagPoison pairType
#guard ¬ materializes (.record #[i32Poison, .tensor #[2] #[i8Poison, i8 7]]) pairType
#guard ¬ materializes (.tensor #[2] #[i32Poison, i32Poison]) (tensorType #[2] i32Type)
#guard ¬ materializes pairPoison (arrayType 2 i8Type)
#guard ¬ materializes (.tensor #[2] #[i8Poison, i8 1]) (arrayType 2 i8Type)
#guard materializesAsPoison i32Poison (.of IntegerType (IntegerType.signless 32))

/-! ## Folds

An `llvm.intr.*.with.overflow` intrinsic does not fold when one operand is poison, on the left or
on the right, and the other is unknown. A fold to `llvm.mlir.poison` of the struct would leave the
`llvm.extractvalue`s that read it, which `llvm-to-gmir` does not lower. -/

/-- Whether `op` folds at the result type `!llvm.struct<(i32, i1)>` with a poison `i32` operand on
the left and an unknown one on the right, or the other way round. -/
private def foldsWithPoisonOperand (op : OpCode) (properties : propertiesOf op) : Bool :=
  [#[some i32Poison, none], #[none, some i32Poison]].any fun operands =>
    (OpCode.foldsTo op properties #[flagType] operands).isSome

#guard ¬ foldsWithPoisonOperand (.llvm .intr__sadd__with__overflow) ()
#guard ¬ foldsWithPoisonOperand (.llvm .intr__uadd__with__overflow) ()
#guard ¬ foldsWithPoisonOperand (.llvm .intr__ssub__with__overflow) ()
#guard ¬ foldsWithPoisonOperand (.llvm .intr__usub__with__overflow) ()
#guard ¬ foldsWithPoisonOperand (.llvm .intr__smul__with__overflow) ()
#guard ¬ foldsWithPoisonOperand (.llvm .intr__umul__with__overflow) ()

/-! ## Axioms -/

/--
info: 'Veir.RuntimeValue.conforms_of_getPoisonForType_eq_some' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.conforms_of_getPoisonForType_eq_some

/--
info: 'Veir.RuntimeValue.isPoison_of_getPoisonForType_eq_some' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isPoison_of_getPoisonForType_eq_some

/--
info: 'Veir.RuntimeValue.isRefinedBy_of_isPoison_of_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_of_isPoison_of_conforms

/--
info: 'Veir.RuntimeValue.isRefinedBy_of_getPoisonForType_eq_some_of_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.isRefinedBy_of_getPoisonForType_eq_some_of_conforms

end Veir

end
