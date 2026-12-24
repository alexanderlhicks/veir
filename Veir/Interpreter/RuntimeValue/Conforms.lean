module

public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.GlobalOpInfo
public import Veir.Dialects.LLZK.Felt.Field

public section

namespace Veir

variable {OpInfo : Type} [HasOpInfo OpInfo]
variable {ctx : WfIRContext OpInfo}

namespace RuntimeValue

/--
  A predicate indicating whether a `RuntimeValue` is a value that is a runtime value
  of a given `TypeAttr`.
-/
@[expose, single_eq]
def Conforms (val : RuntimeValue) (ty : TypeAttr) : Prop :=
  match val, ty with
  | .int bw _, ⟨.integerType intType, _⟩ => intType.bitwidth = bw
  | .float type _, ⟨.floatType floatType, _⟩ => floatType = type
  | .byte bw _, ⟨.byteType byteType, _⟩ => byteType.bitwidth = bw
  | .int bw _, ⟨.modArithType modArithType, _⟩ => modArithType.modulus.type.bitwidth = bw
  | .int bw _, ⟨.indexType _, _⟩ => bw = IndexType.bitwidth
  | .reg _, ⟨.registerType _, _⟩ => True
  | .addr _, ⟨.llvmPointerType _, _⟩ => True
  | .felt fieldType value, ⟨.feltType expectedType, _⟩ =>
    fieldType = expectedType ∧ fieldType.IsCanonical value
  | .vec bw lanes, ⟨.vectorType vecType, _⟩ => vecConforms bw lanes.size vecType = true
  | .ioAddr _, ⟨.ioAddressType _, _⟩ => True
  | .tensor shape elements, ty =>
    match ty.val.tensorLayout? with
    | some layout =>
      ∃ h : layout.elementType.isType,
        shape = layout.shape ∧
        elements.size = layout.numElements ∧
          ∀ i : Fin elements.size, Conforms elements[i] ⟨layout.elementType, h⟩
    | none => False
  | .record members, ⟨.llvmStructType structType, _⟩ =>
    members.size = structType.body.size ∧
      ∀ i : Fin members.size, ∃ h : structType.body[i.val]!.isType,
        Conforms members[i] ⟨structType.body[i.val]!, h⟩
  | _, _ => False
termination_by val

/-
Decides `Conforms`. This is a separate `def`, whose body is not exported, rather than the body of
the instance, which is: `split` refers to a splitter that is private to this module, so an
importer could not unfold the instance.

TODO: Once a Lean release includes leanprover/lean4#17377, which makes such splitters public,
build the instance with `split` again and remove `decideConforms`.
-/
/-- Decide conformance recursively, including tensor sizes, tensor elements and record members. -/
def decideConforms (val : RuntimeValue) (ty : TypeAttr) : Decidable (Conforms val ty) := by
  unfold Conforms
  split <;> try infer_instance
  · next shape elements =>
      have (layout : TensorType) (h) (i : Fin elements.size) :=
        decideConforms elements[i] ⟨layout.elementType, h⟩
      split <;> infer_instance
  · next members structType _ =>
      have (i : Fin members.size) (h) := decideConforms members[i] ⟨structType.body[i.val]!, h⟩
      infer_instance
termination_by val

instance : Decidable (Conforms val ty) := decideConforms val ty

@[simp, grind =]
theorem Conforms.integerType :
    Conforms runtimeValue (.of IntegerType intType) ↔
    ∃ val, runtimeValue = .int intType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.byteType {runtimeValue byteType} :
    Conforms runtimeValue (.of LLVM.ByteType byteType) ↔
    ∃ val, runtimeValue = .byte byteType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.floatType :
    Conforms runtimeValue (.of FloatType fltType) ↔
    ∃ val, runtimeValue = .float fltType val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.modArithType {runtimeValue modArithType} :
    Conforms runtimeValue (.of ModArithType modArithType) ↔
    ∃ val, runtimeValue = .int modArithType.modulus.type.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.indexType :
    Conforms runtimeValue (.of IndexType idxType) ↔
    ∃ val, runtimeValue = .int IndexType.bitwidth val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.registerType :
    Conforms runtimeValue (.of RegisterType regType) ↔
    ∃ val, runtimeValue = .reg val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[simp, grind =]
theorem Conforms.llvmPointerType :
    Conforms runtimeValue (.of LLVM.PointerType ptrType) ↔
    ∃ val, runtimeValue = .addr val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

/--
  A value conforms to a felt type exactly when it is a `felt` value of the same field type whose
  payload is canonical for that type. A payload is canonical when the type names a built-in field
  and the payload is less than the modulus of that field (`FeltType.IsCanonical`).
-/
@[simp, grind =]
theorem Conforms.feltType {runtimeValue feltTy} :
    Conforms runtimeValue (.of FeltType feltTy) ↔
    ∃ val, runtimeValue = .felt feltTy val ∧ feltTy.IsCanonical val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

/--
info: 'Veir.RuntimeValue.Conforms.feltType' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Conforms.feltType

/--
  A tensor value carries the type's shape, with one element per entry of the
  shape's product, every element conforming to the element type.
-/
@[simp, grind =]
theorem Conforms.tensorType {runtimeValue tensorType} :
    Conforms runtimeValue (.of TensorType tensorType) ↔
    ∃ elements, runtimeValue = .tensor tensorType.shape elements ∧
      elements.size = tensorType.numElements ∧
      ∃ h : tensorType.elementType.isType,
        ∀ e ∈ elements, Conforms e ⟨tensorType.elementType, h⟩ := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, reduceCtorEq, false_and,
      exists_false]
  next shape elements =>
    constructor
    · intro ⟨h, hshape, hsize, hall⟩
      refine ⟨elements, ?_, hsize, h, ?_⟩
      · simp [hshape]
      · intro e he
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp he
        exact hall ⟨i, hi⟩
    · intro ⟨elems, heq, hsize, h, hall⟩
      obtain ⟨rfl, rfl⟩ := RuntimeValue.tensor.inj heq
      exact ⟨h, rfl, hsize, fun i => hall _ (Array.getElem_mem i.isLt)⟩

/--
  A value conforms to an LLVM array type of `n` elements exactly when the following conditions
  hold. The value is a tensor of shape `#[n]` with `n` elements. The element attribute of the
  array type is a type, and each element of the tensor conforms to it.
-/
@[simp, grind =]
theorem Conforms.llvmArrayType {runtimeValue} {arrayType : LLVM.ArrayType} :
    Conforms runtimeValue (.of LLVM.ArrayType arrayType) ↔
    ∃ elements, runtimeValue = .tensor #[arrayType.size] elements ∧
      elements.size = arrayType.size ∧
      ∃ h : arrayType.type.isType,
        ∀ e ∈ elements, Conforms e ⟨arrayType.type, h⟩ := by
  have h : Conforms runtimeValue (.of LLVM.ArrayType arrayType) ↔ Conforms runtimeValue
      (.of TensorType { shape := #[arrayType.size], elementType := arrayType.type }) := by
    cases runtimeValue <;> unfold Conforms <;>
      simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, Attribute.tensorLayout?]
  simp [h, TensorType.numElements]

/--
  A tensor conforms to a type exactly when the following conditions hold. The type has a tensor
  layout, and the shape of the layout is the shape of the tensor. The number of elements of the
  tensor is the product of that shape. The element type of the layout is a type, and each element
  of the tensor conforms to it.
-/
@[simp low, grind =]
theorem Conforms.tensor {shape elements} {ty : TypeAttr} :
    Conforms (.tensor shape elements) ty ↔
    ∃ t : TensorType, ty.val.tensorLayout? = some t ∧ shape = t.shape ∧
      elements.size = t.numElements ∧
      ∃ h : t.elementType.isType,
        ∀ i : Fin elements.size, Conforms elements[i] ⟨t.elementType, h⟩ := by
  unfold Conforms
  cases ty.val.tensorLayout? <;> simp

/--
  A value conforms to an LLVM struct type exactly when it is a record with one member for each
  member type of the body, and each member conforms to its member type.
-/
@[simp, grind =]
theorem Conforms.llvmStructType {runtimeValue} {structType : LLVM.StructType} :
    Conforms runtimeValue (.of LLVM.StructType structType) ↔
    ∃ members, runtimeValue = .record members ∧ members.size = structType.body.size ∧
      ∀ i : Fin members.size, ∃ h : structType.body[i.val]!.isType,
        Conforms members[i] ⟨structType.body[i.val]!, h⟩ := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, reduceCtorEq, false_and,
      exists_false, Attribute.tensorLayout?]
  next members => simp

/--
  A record conforms exactly to the LLVM struct types whose body has one member type for each
  member of the record, with each member conforming to its member type.
-/
@[simp low, grind =]
theorem Conforms.record {members} {ty : TypeAttr} :
    Conforms (.record members) ty ↔
    ∃ t : LLVM.StructType, ty = .of LLVM.StructType t ∧ members.size = t.body.size ∧
      ∀ i : Fin members.size, ∃ h : t.body[i.val]!.isType,
        Conforms members[i] ⟨t.body[i.val]!, h⟩ := by
  constructor
  · intro hc
    unfold Conforms at hc
    by_cases hs : ∃ t h, ty = ⟨.llvmStructType t, h⟩
    · obtain ⟨t, _, rfl⟩ := hs
      refine ⟨t, ?_, hc⟩
      grind [TypeAttr.of_def, Attribute.of_def]
    · split at hc
      all_goals grind
  · rintro ⟨t, rfl, hc⟩
    exact Conforms.llvmStructType.mpr ⟨members, rfl, hc⟩

/-- A value that conforms to a type with a tensor layout is a tensor of the shape of the layout. -/
@[grind →]
theorem Conforms.exists_eq_tensor_of_tensorLayout?_eq_some {v : RuntimeValue} {ty : TypeAttr}
    {layout : TensorType} (hv : v.Conforms ty) (hlayout : ty.val.tensorLayout? = some layout) :
    ∃ elements, v = .tensor layout.shape elements := by
  cases v <;> grind [Conforms]

@[simp, grind =]
theorem Conforms.vectorType {runtimeValue vecType} :
    Conforms runtimeValue (.of VectorType vecType) ↔
    ∃ bw lanes, runtimeValue = .vec bw lanes ∧ vecConforms bw lanes.size vecType = true := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject, Attribute.tensorLayout?,
      reduceCtorEq, false_and, exists_false]
  constructor
  · intro h; exact ⟨_, _, rfl, h⟩
  · rintro ⟨bw, lanes, h, h2⟩; cases h; exact h2

@[simp, grind =]
theorem Conforms.ioAddressType {runtimeValue ioAddressType} :
    Conforms runtimeValue (.of Io.AddressType ioAddressType) ↔
    ∃ val, runtimeValue = .ioAddr val := by
  cases runtimeValue <;> unfold Conforms <;>
    simp only [TypeAttr.of_def, Attribute.of_def, IsAttr.inject] <;>
    constructor <;> rintro ⟨⟩ <;> grind

@[expose]
def ArrayConforms (source : Array RuntimeValue) (target : Array TypeAttr) : Prop :=
  source.size = target.size ∧ ∀ (i : Nat) (_ : i < source.size), source[i]!.Conforms target[i]!

theorem ArrayConforms.take_succ_eq {source : Array RuntimeValue} {target : Array TypeAttr} :
    source.size = target.size →
    n < source.size →
    (ArrayConforms (source.take (n + 1)) (target.take (n + 1)) ↔
    (ArrayConforms (source.take n) (target.take n) ∧ (source[n]!).Conforms target[n]!)) := by
  simp only [ArrayConforms]
  intro hsize hn
  constructor
  · rintro ⟨_, h⟩
    constructor
    · constructor; grind
      intro i hi
      grind [h i]
    · grind [h n]
  · rintro ⟨⟨_, h⟩, hn⟩
    constructor; grind
    intro i hi
    grind [h i]

/-! Pointwise conformance of a list of runtime values with a list of type attributes. -/
def ListConforms (source : List RuntimeValue) (target : List TypeAttr) : Prop :=
  match source, target with
  | [], [] => True
  | (x :: xs), (y :: ys) => x.Conforms y ∧ ListConforms xs ys
  | _, _ => False

theorem ListConforms.iff_arrayConforms_toArray :
    ListConforms source target ↔ ArrayConforms source.toArray target.toArray := by
  simp only [ArrayConforms, List.size_toArray, List.getElem!_toArray]
  induction source generalizing target with
  | nil => grind [ListConforms]
  | cons x xs ih =>
    cases target with
    | nil => grind [ListConforms]
    | cons y ys => simp [ListConforms, Nat.forall_lt_succ_left, ih, and_left_comm]

theorem ArrayConforms.iff_listConforms_toList :
    ArrayConforms source target ↔ ListConforms source.toList target.toList := by
  simpa using (ListConforms.iff_arrayConforms_toArray
    (source := source.toList) (target := target.toList)).symm

namespace ListConforms

@[grind .]
theorem cons_inv_right :
    ListConforms source (y :: target) →
    ∃ x xs, source = x :: xs ∧ x.Conforms y ∧ ListConforms xs target := by
  cases source <;> grind [ListConforms]

@[grind .]
theorem cons_inv_left :
    ListConforms (x :: source) target →
    ∃ y ys, target = y :: ys ∧ x.Conforms y ∧ ListConforms source ys := by
  cases target <;> grind [ListConforms]

@[grind .]
theorem nil_inv_right :
    ListConforms source [] → source = [] := by
  cases source <;> simp [ListConforms]

@[grind .]
theorem nil_inv_left :
    ListConforms [] target → target = [] := by
  cases target <;> simp [ListConforms]

end ListConforms

end RuntimeValue
