module

public import Veir.Interpreter.RuntimeValue.Member
public import Veir.Interpreter.RuntimeValue.Conforms

import all Veir.Interpreter.RuntimeValue.Member

/-!
# Lemmas about members of aggregate runtime values

This module gives the constructor equations of the functions of
`Veir.Interpreter.RuntimeValue.Member`. A read after a successful write returns the written
value, and the write keeps the other members. Take a value that conforms to a type, and a
position or path with a member type. The read there returns a member of that type. The write of
a value of that member type returns a value of the original type. Monotonicity with respect to
refinement is in `Veir.Interpreter.Refinement.Lemmas`.
-/

public section

namespace Veir

namespace RuntimeValue

/-! ## Constructor equations

The path equations of this module come in two forms. `simp` uses the `_cons` equations, whose
right side is an `Option.bind`. `grind` uses the `_cons_eq_match` equations, whose right side is
a `match`. On a goal with a `none` read, the core `grind` pattern `Option.bind_assoc` keeps
building larger `bind` terms from the first form. -/

@[simp, grind =]
theorem member?_record {members : Array RuntimeValue} {i : Nat} :
    (record members).member? i = members[i]? := by
  simp only [member?]

@[simp, grind =]
theorem member?_tensor {shape : Array Nat} {elems : Array RuntimeValue} {i : Nat} :
    (tensor shape elems).member? i = if shape.size = 1 then elems[i]? else none := by
  simp only [member?]

@[simp, grind =]
theorem member?_int {w x i} : (int w x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_byte {w x i} : (byte w x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_float {t x i} : (float t x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_addr {x i} : (addr x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_reg {x i} : (reg x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_felt {t x i} : (felt t x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_vec {w x i} : (vec w x).member? i = none := by simp only [member?]
@[simp, grind =]
theorem member?_ioAddr {x i} : (ioAddr x).member? i = none := by simp only [member?]

@[simp, grind =]
theorem setMember?_record {members : Array RuntimeValue} {i : Nat} {x : RuntimeValue} :
    (record members).setMember? i x =
      if i < members.size then some (record (members.setIfInBounds i x)) else none := by
  simp only [setMember?]

@[simp, grind =]
theorem setMember?_tensor {shape : Array Nat} {elems : Array RuntimeValue} {i : Nat}
    {x : RuntimeValue} :
    (tensor shape elems).setMember? i x =
      if shape.size = 1 ∧ i < elems.size then some (tensor shape (elems.setIfInBounds i x))
      else none := by
  simp only [setMember?]

@[simp, grind =]
theorem setMember?_int {w x i y} : (int w x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_byte {w x i y} : (byte w x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_float {t x i y} : (float t x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_addr {x i y} : (addr x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_reg {x i y} : (reg x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_felt {t x i y} : (felt t x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_vec {w x i y} : (vec w x).setMember? i y = none := by simp only [setMember?]
@[simp, grind =]
theorem setMember?_ioAddr {x i y} : (ioAddr x).setMember? i y = none := by simp only [setMember?]

@[simp, grind =]
theorem memberAtPath?_nil {v : RuntimeValue} : v.memberAtPath? [] = some v := by
  simp only [memberAtPath?]

@[simp]
theorem memberAtPath?_cons {v : RuntimeValue} {i : Nat} {path : List Nat} :
    v.memberAtPath? (i :: path) = (v.member? i).bind (·.memberAtPath? path) := by
  simp only [memberAtPath?]

@[grind =]
theorem memberAtPath?_cons_eq_match {v : RuntimeValue} {i : Nat} {path : List Nat} :
    v.memberAtPath? (i :: path) =
      match v.member? i with
      | none => none
      | some member => member.memberAtPath? path := by
  cases h : v.member? i <;> simp [h]

@[simp, grind =]
theorem setMemberAtPath?_nil {v x : RuntimeValue} : v.setMemberAtPath? [] x = some x := by
  simp only [setMemberAtPath?]

@[simp]
theorem setMemberAtPath?_cons {v x : RuntimeValue} {i : Nat} {path : List Nat} :
    v.setMemberAtPath? (i :: path) x =
      (v.member? i).bind fun member =>
        (member.setMemberAtPath? path x).bind (v.setMember? i) := by
  simp only [setMemberAtPath?, Option.bind_eq_bind]

@[grind =]
theorem setMemberAtPath?_cons_eq_match {v x : RuntimeValue} {i : Nat} {path : List Nat} :
    v.setMemberAtPath? (i :: path) x =
      match v.member? i with
      | none => none
      | some member =>
        match member.setMemberAtPath? path x with
        | none => none
        | some inner => v.setMember? i inner := by
  cases h : v.member? i with
  | none => simp [h]
  | some member => cases hw : member.setMemberAtPath? path x <;> simp [h, hw]

/-! ## Reads after writes -/

/-- A write fails at exactly the positions at which a read fails. -/
@[simp]
theorem setMember?_eq_none_iff {v x : RuntimeValue} {i : Nat} :
    v.setMember? i x = none ↔ v.member? i = none := by
  cases v <;> grind [member?, setMember?]

/-- A read at the position of a successful write returns the written value. -/
theorem member?_eq_some_of_setMember?_eq_some {v w x : RuntimeValue} {i : Nat}
    (h : v.setMember? i x = some w) : w.member? i = some x := by
  cases v <;> grind [member?, setMember?]

grind_pattern member?_eq_some_of_setMember?_eq_some => v.setMember? i x, w.member? i where
  guard v.setMember? i x = some w

/-- A successful write at position `i` does not change the member at another position `j`. -/
theorem member?_eq_of_setMember?_eq_some_of_ne {v w x : RuntimeValue} {i j : Nat}
    (h : v.setMember? i x = some w) (hij : i ≠ j) : w.member? j = v.member? j := by
  cases v <;> grind [member?, setMember?]

grind_pattern member?_eq_of_setMember?_eq_some_of_ne => v.setMember? i x, w.member? j where
  guard v.setMember? i x = some w

/-- A write fails along exactly the paths along which a read fails. -/
theorem setMemberAtPath?_eq_none_iff {v x : RuntimeValue} {path : List Nat} :
    v.setMemberAtPath? path x = none ↔ v.memberAtPath? path = none := by
  induction path generalizing v with
  | nil => simp
  | cons i path ih =>
    cases h : v.member? i with
    | none => simp [h]
    | some member =>
      have hi (y : RuntimeValue) : v.setMember? i y ≠ none := by simp [h]
      cases hw : member.setMemberAtPath? path x <;> simp [h, hw, hi, ← ih (v := member)]

grind_pattern setMemberAtPath?_eq_none_iff => v.setMemberAtPath? path x where
  guard v.memberAtPath? path = none

/-- A read along the path of a successful write returns the written value. -/
theorem memberAtPath?_eq_some_of_setMemberAtPath?_eq_some {v w x : RuntimeValue}
    {path : List Nat} (h : v.setMemberAtPath? path x = some w) :
    w.memberAtPath? path = some x := by
  induction path generalizing v w with
  | nil => grind
  | cons i path ih =>
    simp only [setMemberAtPath?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨member, -, inner, hinner, hw⟩ := h
    simp [member?_eq_some_of_setMember?_eq_some hw, ih hinner]

grind_pattern memberAtPath?_eq_some_of_setMemberAtPath?_eq_some =>
    v.setMemberAtPath? path x, w.memberAtPath? path where
  guard v.setMemberAtPath? path x = some w

/--
  A successful write along the path `pre ++ i :: p` does not change the member along a path
  `pre ++ j :: q` with `j ≠ i`.
-/
theorem memberAtPath?_eq_of_setMemberAtPath?_eq_some_of_ne {v w x : RuntimeValue}
    {pre p q : List Nat} {i j : Nat} (h : v.setMemberAtPath? (pre ++ i :: p) x = some w)
    (hij : i ≠ j) : w.memberAtPath? (pre ++ j :: q) = v.memberAtPath? (pre ++ j :: q) := by
  induction pre generalizing v w with
  | nil =>
    simp only [List.nil_append, setMemberAtPath?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨member, -, inner, -, hw⟩ := h
    simp [member?_eq_of_setMember?_eq_some_of_ne hw hij]
  | cons k pre ih =>
    simp only [List.cons_append, setMemberAtPath?_cons, Option.bind_eq_some_iff] at h
    obtain ⟨member, hmember, inner, hinner, hw⟩ := h
    simp [hmember, member?_eq_some_of_setMember?_eq_some hw, ih hinner]

end RuntimeValue

/-! ## Member types -/

namespace TypeAttr

@[simp, grind =]
theorem memberType?_llvmStructType {structType : LLVM.StructType} {i : Nat} :
    (of LLVM.StructType structType).memberType? i =
      structType.body[i]?.bind fun member =>
        if h : member.isType then some ⟨member, h⟩ else none := by
  simp only [memberType?, of_def, Attribute.of_def, IsAttr.inject]

@[simp, grind =]
theorem memberType?_llvmArrayType {arrayType : LLVM.ArrayType} {i : Nat} :
    (of LLVM.ArrayType arrayType).memberType? i =
      if i < arrayType.size then
        if h : arrayType.type.isType then some ⟨arrayType.type, h⟩ else none
      else none := by
  grind [memberType?, TensorType.numElements]

@[simp, grind =]
theorem memberType?_tensorType {tensorType : TensorType} {i : Nat} :
    (of TensorType tensorType).memberType? i =
      if tensorType.shape.size = 1 ∧ i < tensorType.numElements then
        if h : tensorType.elementType.isType then some ⟨tensorType.elementType, h⟩ else none
      else none := by
  grind [memberType?]

/-- A type that is not an LLVM struct type and has no tensor layout has no member types. -/
theorem memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne {ty : TypeAttr} {i : Nat}
    (hlayout : ty.val.tensorLayout? = none)
    (hstruct : ∀ structType, ty ≠ .of LLVM.StructType structType) : ty.memberType? i = none := by
  obtain ⟨attr, isType⟩ := ty
  simp only [memberType?]
  split
  · next _ structType => exact absurd (by grind [of_def, Attribute.of_def]) (hstruct structType)
  · grind

@[simp, grind =]
theorem memberType?_integerType {t i} : (of IntegerType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_byteType {t i} : (of LLVM.ByteType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_floatType {t i} : (of FloatType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_modArithType {t i} : (of ModArithType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_indexType {t i} : (of IndexType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_registerType {t i} : (of RegisterType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_llvmPointerType {t i} : (of LLVM.PointerType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_vectorType {t i} : (of VectorType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_ioAddressType {t i} : (of Io.AddressType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)
@[simp, grind =]
theorem memberType?_feltType {t i} : (of FeltType t).memberType? i = none :=
  memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne (by grind) (by grind)

@[simp, grind =]
theorem memberTypeAtPath?_nil {ty : TypeAttr} : ty.memberTypeAtPath? [] = some ty := by
  simp only [memberTypeAtPath?]

@[simp]
theorem memberTypeAtPath?_cons {ty : TypeAttr} {i : Nat} {path : List Nat} :
    ty.memberTypeAtPath? (i :: path) = (ty.memberType? i).bind (·.memberTypeAtPath? path) := by
  simp only [memberTypeAtPath?]

@[grind =]
theorem memberTypeAtPath?_cons_eq_match {ty : TypeAttr} {i : Nat} {path : List Nat} :
    ty.memberTypeAtPath? (i :: path) =
      match ty.memberType? i with
      | none => none
      | some member => member.memberTypeAtPath? path := by
  cases h : ty.memberType? i <;> simp [h]

/--
  A type has the member type `t` at position `i` in exactly two cases. The first case is an LLVM
  struct type whose body has the type `t` at `i`. The second case is a type with a rank-1 tensor
  layout that has more than `i` elements and the element type `t`.
-/
theorem memberType?_eq_some_iff {ty t : TypeAttr} {i : Nat} :
    ty.memberType? i = some t ↔
      (∃ structType, ty = .of LLVM.StructType structType ∧ structType.body[i]? = some t.val) ∨
      (∃ layout, ty.val.tensorLayout? = some layout ∧ layout.shape.size = 1 ∧
        i < layout.numElements ∧ layout.elementType = t.val) := by
  obtain ⟨attr, isType⟩ := ty
  obtain ⟨memberType, memberIsType⟩ := t
  simp only [memberType?]
  split <;> grind [of_def, Attribute.of_def]

end TypeAttr

/-! ## Conformance -/

namespace RuntimeValue

/--
  In a value that conforms to `ty`, the read at a position with member type `t` succeeds, and the
  member conforms to `t`.
-/
theorem member?_conforms {v : RuntimeValue} {ty t : TypeAttr} {i : Nat}
    (hv : v.Conforms ty) (ht : ty.memberType? i = some t) :
    ∃ x, v.member? i = some x ∧ x.Conforms t := by
  obtain ⟨memberType, isType⟩ := t
  rcases TypeAttr.memberType?_eq_some_iff.mp ht with
    ⟨structType, rfl, hi⟩ | ⟨layout, hlayout, hrank, hi, rfl⟩
  · obtain ⟨members, rfl, hsize, hmembers⟩ := Conforms.llvmStructType.mp hv
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
    obtain ⟨_, hmember⟩ := hmembers ⟨i, by omega⟩
    exact ⟨members[i], by simp [hsize, hlt], by simpa [hlt] using hmember⟩
  · obtain ⟨elements, rfl⟩ := hv.exists_eq_tensor_of_tensorLayout?_eq_some hlayout
    obtain ⟨layout', hlayout', -, hsize, _, helements⟩ := Conforms.tensor.mp hv
    obtain rfl : layout' = layout := Option.some.inj (hlayout'.symm.trans hlayout)
    exact ⟨elements[i], by simp [hrank, hsize, hi], helements ⟨i, by omega⟩⟩

/--
  Take a value that conforms to `ty` and a position with the member type `t`. The write of a value
  that conforms to `t` at that position succeeds, and the result conforms to `ty`.
-/
theorem setMember?_conforms {v x : RuntimeValue} {ty t : TypeAttr} {i : Nat}
    (hv : v.Conforms ty) (ht : ty.memberType? i = some t) (hx : x.Conforms t) :
    ∃ w, v.setMember? i x = some w ∧ w.Conforms ty := by
  obtain ⟨memberType, isType⟩ := t
  rcases TypeAttr.memberType?_eq_some_iff.mp ht with
    ⟨structType, rfl, hi⟩ | ⟨layout, hlayout, hrank, hi, rfl⟩
  · obtain ⟨members, rfl, hsize, hmembers⟩ := Conforms.llvmStructType.mp hv
    obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp hi
    refine ⟨.record (members.setIfInBounds i x), by simp [hsize, hlt],
      Conforms.llvmStructType.mpr ⟨_, rfl, by simpa using hsize, fun j => ?_⟩⟩
    obtain ⟨h, hmember⟩ := hmembers ⟨j.val, by simpa using j.isLt⟩
    refine ⟨h, ?_⟩
    rw [Fin.getElem_fin, Array.getElem_setIfInBounds]
    split
    · next hij => simpa [← hij, hlt] using hx
    · exact hmember
  · obtain ⟨elements, rfl⟩ := hv.exists_eq_tensor_of_tensorLayout?_eq_some hlayout
    obtain ⟨layout', hlayout', -, hsize, _, helements⟩ := Conforms.tensor.mp hv
    obtain rfl : layout' = layout := Option.some.inj (hlayout'.symm.trans hlayout)
    refine ⟨.tensor layout'.shape (elements.setIfInBounds i x), by simp [hrank, hsize, hi],
      Conforms.tensor.mpr ⟨_, hlayout, rfl, by simpa using hsize, isType, fun j => ?_⟩⟩
    rw [Fin.getElem_fin, Array.getElem_setIfInBounds]
    split
    · exact hx
    · exact helements ⟨j.val, by simpa using j.isLt⟩

/--
  In a value that conforms to `ty`, the read along a path with member type `t` succeeds, and the
  member conforms to `t`.
-/
theorem memberAtPath?_conforms {v : RuntimeValue} {ty t : TypeAttr} {path : List Nat}
    (hv : v.Conforms ty) (ht : ty.memberTypeAtPath? path = some t) :
    ∃ x, v.memberAtPath? path = some x ∧ x.Conforms t := by
  induction path generalizing v ty with
  | nil => grind
  | cons i path ih =>
    simp only [TypeAttr.memberTypeAtPath?_cons, Option.bind_eq_some_iff] at ht
    obtain ⟨memberType, hmemberType, ht⟩ := ht
    obtain ⟨member, hmember, hconforms⟩ := member?_conforms hv hmemberType
    obtain ⟨x, hx, hxConforms⟩ := ih hconforms ht
    exact ⟨x, by simp [hmember, hx], hxConforms⟩

/--
  Take a value that conforms to `ty` and a path with the member type `t`. The write of a value
  that conforms to `t` along that path succeeds, and the result conforms to `ty`.
-/
theorem setMemberAtPath?_conforms {v x : RuntimeValue} {ty t : TypeAttr} {path : List Nat}
    (hv : v.Conforms ty) (ht : ty.memberTypeAtPath? path = some t) (hx : x.Conforms t) :
    ∃ w, v.setMemberAtPath? path x = some w ∧ w.Conforms ty := by
  induction path generalizing v ty with
  | nil => grind
  | cons i path ih =>
    simp only [TypeAttr.memberTypeAtPath?_cons, Option.bind_eq_some_iff] at ht
    obtain ⟨memberType, hmemberType, ht⟩ := ht
    obtain ⟨member, hmember, hconforms⟩ := member?_conforms hv hmemberType
    obtain ⟨inner, hinner, hinnerConforms⟩ := ih hconforms ht
    obtain ⟨w, hw, hwConforms⟩ := setMember?_conforms hv hmemberType hinnerConforms
    exact ⟨w, by simp [hmember, hinner, hw], hwConforms⟩

end RuntimeValue

end Veir

end
