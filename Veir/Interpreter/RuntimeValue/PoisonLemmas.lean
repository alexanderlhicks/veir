module

public import Veir.Interpreter.RuntimeValue.Conforms

import Veir.Data.LLVM.Byte.Bitblast
import all Veir.Interpreter.RuntimeValue.Basic

/-!
# Lemmas about poison values

This module gives the equations of `RuntimeValue.getPoisonForType` at integer, byte, float and
LLVM pointer types, at LLVM struct types and at the types with a tensor layout, and of
`RuntimeValue.isPoison` at each constructor. The poison value of a type conforms to the type and
is wholly poison. `RuntimeValue.isRefinedBy_of_isPoison_of_conforms` in
`Veir.Interpreter.Refinement.Lemmas` shows that a wholly poison value is refined by every value of
each type to which it conforms.
-/

public section

namespace Veir

namespace RuntimeValue

/-! ## Constructor equations -/

@[simp, grind =]
theorem isPoison_int {w : Nat} {x : Data.LLVM.Int w} :
    (int w x).isPoison = decide (x = .poison) := by
  cases x <;> simp [isPoison]

@[simp, grind =]
theorem isPoison_byte {w : Nat} {x : Data.LLVM.Byte w} :
    (byte w x).isPoison = (x.poison == BitVec.allOnes w) := by
  simp only [isPoison]

@[simp, grind =]
theorem isPoison_float {t : FloatType} {x : Data.LLVM.Float t.format} :
    (float t x).isPoison = decide (x = .poison) := by
  cases x <;> simp [isPoison]

@[simp, grind =]
theorem isPoison_addr {x : Data.LLVM.Ptr} : (addr x).isPoison = decide (x = .poison) := by
  cases x <;> simp [isPoison]

@[simp, grind =]
theorem isPoison_reg {x : Data.RISCV.Reg} : (reg x).isPoison = false := by simp [isPoison]

@[simp, grind =]
theorem isPoison_felt {t : FeltType} {x : Nat} : (felt t x).isPoison = false := by simp [isPoison]

@[simp, grind =]
theorem isPoison_tensor {shape : Array Nat} {elems : Array RuntimeValue} :
    (tensor shape elems).isPoison = elems.all isPoison := by
  simp only [isPoison]

@[simp, grind =]
theorem isPoison_record {members : Array RuntimeValue} :
    (record members).isPoison = members.all isPoison := by
  simp only [isPoison]

@[simp, grind =]
theorem getPoisonForType_integerType {t : IntegerType} :
    getPoisonForType (.of IntegerType t) = some (.int t.bitwidth .poison) := by
  rw [getPoisonForType.eq_def]; grind

@[simp, grind =]
theorem getPoisonForType_byteType {t : LLVM.ByteType} :
    getPoisonForType (.of LLVM.ByteType t) = some (.byte t.bitwidth Data.LLVM.Byte.allPoison) := by
  rw [getPoisonForType.eq_def]; grind

@[simp, grind =]
theorem getPoisonForType_floatType {t : FloatType} :
    getPoisonForType (.of FloatType t) = some (.float t .poison) := by
  rw [getPoisonForType.eq_def]; grind

@[simp, grind =]
theorem getPoisonForType_llvmPointerType {t : LLVM.PointerType} :
    getPoisonForType (.of LLVM.PointerType t) = some (.addr .poison) := by
  rw [getPoisonForType.eq_def]; grind

@[simp, grind =]
theorem getPoisonForType_llvmStructType {structType : LLVM.StructType} :
    getPoisonForType (.of LLVM.StructType structType) =
      (structType.body.mapM fun (member : Attribute) =>
        if h : member.isType then getPoisonForType ⟨member, h⟩ else none).map .record := by
  rw [getPoisonForType.eq_def]; grind

/--
  A type with a tensor layout has the poison value that `emptyTensor` builds from the layout and the
  poison value of its element type. It has no poison value if the element attribute of the layout is
  not a type, or if the element type has no poison value.
-/
theorem getPoisonForType_of_tensorLayout?_eq_some {ty : TypeAttr} {layout : TensorType}
    (h : ty.val.tensorLayout? = some layout) :
    getPoisonForType ty =
      if he : layout.elementType.isType then
        (getPoisonForType ⟨layout.elementType, he⟩).map (emptyTensor layout)
      else none := by
  rw [getPoisonForType.eq_def]
  split <;> grind

@[simp, grind =]
theorem getPoisonForType_tensorType {tensorType : TensorType} :
    getPoisonForType (.of TensorType tensorType) =
      if h : tensorType.elementType.isType then
        (getPoisonForType ⟨tensorType.elementType, h⟩).map (emptyTensor tensorType)
      else none :=
  getPoisonForType_of_tensorLayout?_eq_some (by simp)

@[simp, grind =]
theorem getPoisonForType_llvmArrayType {arrayType : LLVM.ArrayType} :
    getPoisonForType (.of LLVM.ArrayType arrayType) =
      if h : arrayType.type.isType then
        (getPoisonForType ⟨arrayType.type, h⟩).map fun p =>
          .tensor #[arrayType.size] (Array.replicate arrayType.size p)
      else none := by
  rw [getPoisonForType_of_tensorLayout?_eq_some (ty := .of LLVM.ArrayType arrayType)
    (layout := { shape := #[arrayType.size], elementType := arrayType.type }) (by simp)]
  simp [emptyTensor.eq_unfold, TensorType.numElements]

/-! ## Conformance and poison -/

/-- The poison value of a type conforms to the type. -/
theorem conforms_of_getPoisonForType_eq_some {ty : TypeAttr} {v : RuntimeValue}
    (h : getPoisonForType ty = some v) : v.Conforms ty := by
  fun_induction getPoisonForType ty generalizing v
  case case1 ty t hty =>
    cases h
    simp [show ty = .of IntegerType t from Subtype.ext (by simp [hty])]
  case case2 ty t hty =>
    cases h
    simp [show ty = .of LLVM.ByteType t from Subtype.ext (by simp [hty])]
  case case3 ty t hty =>
    cases h
    simp [show ty = .of FloatType t from Subtype.ext (by simp [hty])]
  case case4 ty t hty =>
    cases h
    simp [show ty = .of LLVM.PointerType t from Subtype.ext (by simp [hty])]
  case case5 ty structType hty ih =>
    obtain ⟨members, hmembers, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [show ty = .of LLVM.StructType structType from Subtype.ext (by simp [hty])]
    have hsize := Array.size_eq_of_mapM_eq_some hmembers
    refine Conforms.llvmStructType.mpr ⟨members, rfl, hsize.symm, fun i => ?_⟩
    have hi : i.val < structType.body.size := by omega
    have hm := Array.mapM_option_eq_some_implies hmembers i i.isLt
    simp only [getElem!_pos structType.body i.val hi]
    split at hm
    · next hmem => exact ⟨hmem, ih _ (Array.getElem_mem hi) hmem hm⟩
    · simp at hm
  case case6 layout he _ _ _ _ _ hlayout ih =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [emptyTensor, Conforms.tensor]
    exact ⟨layout, hlayout, rfl, by simp, he, fun i => by simpa using ih hp⟩
  all_goals simp at h

/-- The poison value of a type is wholly poison. -/
theorem isPoison_of_getPoisonForType_eq_some {ty : TypeAttr} {v : RuntimeValue}
    (h : getPoisonForType ty = some v) : v.isPoison := by
  fun_induction getPoisonForType ty generalizing v
  case case5 ih =>
    obtain ⟨members, hmembers, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [isPoison_record, Array.all_eq_true]
    intro i hi
    have hm := Array.mapM_option_eq_some_implies hmembers i hi
    split at hm
    · next hmem => exact ih _ (Array.getElem_mem _) hmem hm
    · simp at hm
  case case6 ih =>
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [emptyTensor, isPoison_tensor, Array.all_eq_true, Array.getElem_replicate]
    exact fun _ _ => ih hp
  all_goals cases h
  all_goals simp

end RuntimeValue

end Veir

end
