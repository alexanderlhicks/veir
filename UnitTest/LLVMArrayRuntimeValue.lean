module

import Veir.Interpreter.Refinement.Lemmas
meta import Veir.Interpreter.Refinement.Lemmas

/-!
# LLVM array runtime values

Tests for `Attribute.tensorLayout?` and for the conformance of `RuntimeValue.tensor` values to
LLVM array types.
-/

public section

namespace Veir

private def i8 (n : Int) : RuntimeValue := .int 8 (.val (BitVec.ofInt 8 n))

private def i32 (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def i8Poison : RuntimeValue := .int 8 .poison

private def i8Type : Attribute := .integerType { bitwidth := 8 }

private def i32Type : Attribute := .integerType { bitwidth := 32 }

/-- `!llvm.array<size x elementType>` -/
private def arrayType (size : Nat) (elementType : Attribute) : TypeAttr :=
  .of LLVM.ArrayType { size := size, type := elementType }

/-- `!llvm.array<2 x !llvm.array<2 x i8>>` -/
private def nestedArrayType : TypeAttr :=
  arrayType 2 (.llvmArrayType { size := 2, type := i8Type })

/-- `tensor<shape x i8>` -/
private def i8TensorType (shape : Array Nat) : TypeAttr :=
  .of TensorType { shape := shape, elementType := i8Type }

/-- `!llvm.struct<(i32, i8)>` -/
private def pairStruct : LLVM.StructType :=
  { name := none, packed := false, body := #[i32Type, i8Type] }

/-- The rank-1 tensor of two rank-1 tensors `[[1, 2], [3, 4]]` -/
private def nestedValue : RuntimeValue :=
  .tensor #[2] #[.tensor #[2] #[i8 1, i8 2], .tensor #[2] #[i8 3, i8 4]]

/-! ## Tensor layout

A builtin tensor type is its own layout. An LLVM array type of `n` elements has the rank-1 layout
of shape `#[n]`, also when its elements are arrays. Every other attribute has no layout. -/

#guard (Attribute.tensorType { shape := #[2, 3], elementType := i8Type }).tensorLayout? =
  some { shape := #[2, 3], elementType := i8Type }
#guard (Attribute.llvmArrayType { size := 4, type := i8Type }).tensorLayout? =
  some { shape := #[4], elementType := i8Type }
#guard nestedArrayType.val.tensorLayout? =
  some { shape := #[2], elementType := .llvmArrayType { size := 2, type := i8Type } }
#guard i32Type.tensorLayout? = none
#guard (Attribute.llvmStructType { pairStruct with body := #[i32Type] }).tensorLayout? = none
#guard (Attribute.vectorType { shape := #[4], elementType := i8Type }).tensorLayout? = none

/-! With `simp`, a tensor type is its own layout and a vector type has no layout. Also with
`simp`, an LLVM array type of `n` elements has the rank-1 layout of shape `#[n]`. -/

example (t : TensorType) : (Attribute.of TensorType t).tensorLayout? = some t := by
  simp

example (t : LLVM.ArrayType) :
    (Attribute.of LLVM.ArrayType t).tensorLayout? =
      some { shape := #[t.size], elementType := t.type } := by
  simp

example (t : VectorType) : (Attribute.of VectorType t).tensorLayout? = none := by
  simp

/-! ## Conformance to LLVM array types

A tensor conforms to an LLVM array type of `n` elements exactly when the following conditions
hold. Its shape is `#[n]`, it has `n` elements, the element attribute of the array type is a type,
and each element conforms to it. The value follows the type: an array of arrays is a rank-1 tensor
of rank-1 tensors. One value conforms to `!llvm.array<2 x i8>` and to `tensor<2xi8>`. -/

#guard (RuntimeValue.tensor #[2] #[i8 7, i8 9]).Conforms (arrayType 2 i8Type)
#guard (RuntimeValue.tensor #[2] #[i8 7, i8 9]).Conforms (i8TensorType #[2])
#guard (RuntimeValue.tensor #[2] #[i8Poison, i8 9]).Conforms (arrayType 2 i8Type)
#guard nestedValue.Conforms nestedArrayType
#guard (RuntimeValue.record #[i32 1, .tensor #[2] #[i8 7, i8 9]]).Conforms
  (.of LLVM.StructType
    { name := none, packed := false,
      body := #[i32Type, .llvmArrayType { size := 2, type := i8Type }] })
#guard (RuntimeValue.tensor #[2] #[.record #[i32 1, i8 7], .record #[i32 2, i8 9]]).Conforms
  (arrayType 2 (.llvmStructType pairStruct))
#guard (RuntimeValue.tensor #[0] #[]).Conforms (arrayType 0 i8Type)

/-! A wrong number of elements, a wrong shape, a wrongly typed element, and a mismatched kind of
value or type do not conform. A flat rank-2 tensor is not an array of arrays, and a tensor of
tensors is not a rank-2 tensor. Integer and vector types take no tensor. An array type whose
element attribute is not a type accepts no value, not even the empty tensor. -/

#guard ¬ (RuntimeValue.tensor #[2] #[i8 7]).Conforms (arrayType 2 i8Type)
#guard ¬ (RuntimeValue.tensor #[2] #[i8 7, i8 9, i8 1]).Conforms (arrayType 2 i8Type)
#guard ¬ (RuntimeValue.tensor #[3] #[i8 7, i8 9]).Conforms (arrayType 2 i8Type)
#guard ¬ (RuntimeValue.tensor #[2] #[i8 7, i32 9]).Conforms (arrayType 2 i8Type)
#guard ¬ (RuntimeValue.tensor #[2, 2] #[i8 1, i8 2, i8 3, i8 4]).Conforms nestedArrayType
#guard ¬ (RuntimeValue.tensor #[2] #[.tensor #[2] #[i8 1, i8 2], .tensor #[1] #[i8 3]]).Conforms
  nestedArrayType
#guard ¬ nestedValue.Conforms (i8TensorType #[2, 2])
#guard ¬ (RuntimeValue.tensor #[] #[i8 7]).Conforms (arrayType 1 i8Type)
#guard ¬ (RuntimeValue.record #[i8 7, i8 9]).Conforms (arrayType 2 i8Type)
#guard ¬ (i8 7).Conforms (arrayType 1 i8Type)
#guard ¬ (RuntimeValue.tensor #[2] #[i8 7, i8 9]).Conforms (.of IntegerType { bitwidth := 8 })
#guard ¬ (RuntimeValue.tensor #[] #[i8 7]).Conforms (.of IntegerType { bitwidth := 8 })
#guard ¬ (RuntimeValue.tensor #[4] #[i8 1, i8 2, i8 3, i8 4]).Conforms
  (.of VectorType { shape := #[4], elementType := i8Type })
#guard ¬ (RuntimeValue.tensor #[1] #[i8 7]).Conforms (arrayType 1 (.unitAttr {}))
#guard ¬ (RuntimeValue.tensor #[0] #[]).Conforms (arrayType 0 (.unitAttr {}))

/-! A value that refines a conforming array, with a poison element made defined, conforms. -/

example : (RuntimeValue.tensor #[2] #[i8 7, i8 9]).Conforms (arrayType 2 i8Type) := by
  refine RuntimeValue.Conforms.of_isRefinedBy (source := .tensor #[2] #[i8Poison, i8 9]) ?_ ?_
  · simp [arrayType, i8Type, i8, i8Poison]
  · simp [i8, i8Poison, Data.LLVM.Int.isRefinedBy_eq]

/-! ## Simp and grind lemmas

With `simp`, operand conformance to an LLVM array type becomes a rank-1 tensor with conforming
elements. Also with `simp`, no tensor conforms to a struct type or to a type without a tensor
layout. With `grind`, conformance to an LLVM array type gives the shape and the number of
elements. With `grind`, conformance of a tensor to an unknown type gives a tensor layout of that
type. Also with `grind`, no tensor conforms to a vector type or to a function type. Neither type
has a tensor layout. -/

example (operands : Array RuntimeValue) (t : LLVM.ArrayType) :
    RuntimeValue.ArrayConforms operands #[.of LLVM.ArrayType t] ↔
    ∃ elements,
      (elements.size = t.size ∧
        ∃ h : t.type.isType, ∀ e ∈ elements, RuntimeValue.Conforms e ⟨t.type, h⟩) ∧
      operands = #[.tensor #[t.size] elements] := by
  simp

example (shape : Array Nat) (elements : Array RuntimeValue) (t : LLVM.StructType) :
    ¬ (RuntimeValue.tensor shape elements).Conforms (.of LLVM.StructType t) := by
  simp

example (shape : Array Nat) (elements : Array RuntimeValue) (type : TypeAttr)
    (h : type.val.tensorLayout? = none) :
    ¬ (RuntimeValue.tensor shape elements).Conforms type := by
  simp [h]

example (value : RuntimeValue) (t : LLVM.ArrayType) (h : value.Conforms (.of LLVM.ArrayType t)) :
    ∃ elements, value = .tensor #[t.size] elements ∧ elements.size = t.size := by
  grind

example (shape : Array Nat) (elements : Array RuntimeValue) (type : TypeAttr)
    (h : (RuntimeValue.tensor shape elements).Conforms type) :
    ∃ layout, type.val.tensorLayout? = some layout ∧ shape = layout.shape ∧
      elements.size = layout.numElements := by
  grind

example (shape : Array Nat) (elements : Array RuntimeValue) (t : VectorType) :
    ¬ (RuntimeValue.tensor shape elements).Conforms (.of VectorType t) := by
  grind

example (shape : Array Nat) (elements : Array RuntimeValue) (t : FunctionType) :
    ¬ (RuntimeValue.tensor shape elements).Conforms (.of FunctionType t) := by
  grind

/-! ## Axioms

The conformance characterizations of tensors and arrays, and the conformance of refining values,
use only the standard axioms. -/

/--
info: 'Veir.RuntimeValue.Conforms.tensor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.tensor

/--
info: 'Veir.RuntimeValue.Conforms.llvmArrayType' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.llvmArrayType

/--
info: 'Veir.RuntimeValue.Conforms.tensorType' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.tensorType

/--
info: 'Veir.RuntimeValue.Conforms.of_isRefinedBy' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.of_isRefinedBy

end Veir

end
