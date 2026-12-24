module

import Veir.Interpreter.Refinement.Lemmas
meta import Veir.Interpreter.Refinement.Lemmas

/-!
# Members of aggregate runtime values

Tests for the reads and writes of members of records and rank-1 tensors, at a position and along
a path. The tests also cover the member types of aggregate types and the lemmas that relate reads
and writes to conformance and refinement.
-/

public section

namespace Veir

private def i8 (n : Int) : RuntimeValue := .int 8 (.val (BitVec.ofInt 8 n))

private def i32 (n : Int) : RuntimeValue := .int 32 (.val (BitVec.ofInt 32 n))

private def i32Poison : RuntimeValue := .int 32 .poison

private def i8Type : Attribute := .integerType { bitwidth := 8 }

private def i32Type : Attribute := .integerType { bitwidth := 32 }

/-- `!llvm.array<size x elementType>` -/
private def arrayType (size : Nat) (elementType : Attribute) : TypeAttr :=
  .of LLVM.ArrayType { size := size, type := elementType }

/-- `!llvm.struct<(i32, !llvm.array<2 x i8>)>` -/
private def pairType : TypeAttr :=
  .of LLVM.StructType
    { name := none, packed := false, body := #[i32Type, (arrayType 2 i8Type).val] }

/-- `{i32 1, [2 x i8] [7, 9]}` -/
private def pair : RuntimeValue := .record #[i32 1, .tensor #[2] #[i8 7, i8 9]]

/-- The value `[[1, 2], [3, 4]]` of `!llvm.array<2 x !llvm.array<2 x i8>>` -/
private def nested : RuntimeValue :=
  .tensor #[2] #[.tensor #[2] #[i8 1, i8 2], .tensor #[2] #[i8 3, i8 4]]

/-- A rank-2 tensor with the elements of `nested` -/
private def matrix : RuntimeValue := .tensor #[2, 2] #[i8 1, i8 2, i8 3, i8 4]

/-! ## Reads

A read returns member `i` of a record or element `i` of a rank-1 tensor. A path descends through
nested aggregates, and the empty path reads the value itself. -/

#guard pair.memberAtPath? [0] = some (i32 1)
#guard pair.memberAtPath? [1] = some (.tensor #[2] #[i8 7, i8 9])
#guard pair.memberAtPath? [1, 0] = some (i8 7)
#guard pair.memberAtPath? [1, 1] = some (i8 9)
#guard nested.memberAtPath? [1, 0] = some (i8 3)
#guard pair.memberAtPath? [] = some pair
#guard pair.member? 1 = pair.memberAtPath? [1]

/-! A read is `none` at a position that is not below the number of members, along a path
through a scalar, and for a scalar. A tensor of rank 0 or rank 2 has no positions. -/

#guard pair.member? 2 = none
#guard (RuntimeValue.tensor #[2] #[i8 7, i8 9]).member? 2 = none
#guard (RuntimeValue.record #[]).member? 0 = none
#guard (RuntimeValue.tensor #[0] #[]).member? 0 = none
#guard pair.memberAtPath? [0, 0] = none
#guard (i8 7).memberAtPath? [0] = none
#guard (RuntimeValue.tensor #[] #[i8 7]).member? 0 = none
#guard matrix.memberAtPath? [0] = none

/-! The positions of a rank-1 tensor are the indices of its element array, also in a tensor whose
shape disagrees with its number of elements. Such a tensor conforms to no type. -/

#guard (RuntimeValue.tensor #[1] #[i8 7, i8 9]).member? 1 = some (i8 9)
#guard (RuntimeValue.tensor #[3] #[i8 7, i8 9]).member? 2 = none
#guard (RuntimeValue.tensor #[1] #[i8 7, i8 9]).setMember? 1 (i8 5) =
  some (.tensor #[1] #[i8 7, i8 5])
#guard (RuntimeValue.tensor #[3] #[i8 7, i8 9]).setMember? 2 (i8 5) = none

/-! ## Writes

A write sets the member at a position or along a path to the written value. It keeps every other
member, the number of members and the shape. A write along the empty path returns the written
value. -/

#guard pair.setMemberAtPath? [1, 1] (i8 5) = some (.record #[i32 1, .tensor #[2] #[i8 7, i8 5]])
#guard pair.setMember? 0 (i32 4) = some (.record #[i32 4, .tensor #[2] #[i8 7, i8 9]])
#guard nested.setMemberAtPath? [1, 0] (i8 5) =
  some (.tensor #[2] #[.tensor #[2] #[i8 1, i8 2], .tensor #[2] #[i8 5, i8 4]])
#guard pair.setMemberAtPath? [] (i8 5) = some (i8 5)
#guard (RuntimeValue.record #[i32Poison, i8 7]).setMember? 0 (i32 4) =
  some (.record #[i32 4, i8 7])
#guard ((RuntimeValue.record #[i32Poison, i8 7]).setMember? 0 (i32 4)).bind (·.member? 0) =
  some (i32 4)
#guard ((RuntimeValue.record #[i32Poison, i8 7]).setMember? 0 (i32 4)).bind (·.member? 1) =
  some (i8 7)
#guard (pair.setMemberAtPath? [1, 1] (i8 5)).bind (·.memberAtPath? [1, 0]) = some (i8 7)
#guard (pair.setMemberAtPath? [1, 1] (i8 5)).bind (·.memberAtPath? [0]) = some (i32 1)

/-! A write is `none` where the read is `none`. The tests cover a position past the end, a path
through a scalar, and tensors of rank 0 and rank 2. -/

#guard pair.setMember? 2 (i8 5) = none
#guard (RuntimeValue.tensor #[2] #[i8 7, i8 9]).setMember? 2 (i8 5) = none
#guard pair.setMemberAtPath? [0, 0] (i8 5) = none
#guard pair.setMemberAtPath? [1, 2] (i8 5) = none
#guard (i8 7).setMember? 0 (i8 5) = none
#guard (RuntimeValue.tensor #[] #[i8 7]).setMember? 0 (i8 5) = none
#guard matrix.setMember? 0 (i8 5) = none

/-! ## Member types

The member type of an LLVM struct type at a position is the member type of its body. The member
type of a type with a rank-1 tensor layout is the element type, at the positions below the
number of elements. There is no member type past the end or at an attribute that is not a type.
A tensor type of another rank and a scalar type have no member types. -/

#guard pairType.memberType? 0 = some (.of IntegerType { bitwidth := 32 })
#guard pairType.memberType? 1 = some (arrayType 2 i8Type)
#guard (arrayType 2 i8Type).memberType? 1 = some (.of IntegerType { bitwidth := 8 })
#guard (TypeAttr.of TensorType { shape := #[2], elementType := i8Type }).memberType? 1 =
  some (.of IntegerType { bitwidth := 8 })
#guard pairType.memberTypeAtPath? [1, 0] = some (.of IntegerType { bitwidth := 8 })
#guard pairType.memberTypeAtPath? [] = some pairType

#guard pairType.memberType? 2 = none
#guard (arrayType 2 i8Type).memberType? 2 = none
#guard (arrayType 0 i8Type).memberType? 0 = none
#guard (TypeAttr.of IntegerType { bitwidth := 32 }).memberType? 0 = none
#guard (TypeAttr.of LLVM.StructType
  { name := none, packed := false, body := #[.unitAttr {}, i8Type] }).memberType? 0 = none
#guard (arrayType 2 (.unitAttr {})).memberType? 0 = none
#guard (TypeAttr.of TensorType { shape := #[2, 2], elementType := i8Type }).memberType? 0 = none
#guard (TypeAttr.of TensorType { shape := #[], elementType := i8Type }).memberType? 0 = none
#guard pairType.memberTypeAtPath? [0, 0] = none
#guard pairType.memberTypeAtPath? [1, 2] = none

/-! ## Conformance

A write of a member that conforms to the member type gives a value that conforms to the type
of the aggregate. The write does not check the type: a member of another width is written, and
the result does not conform. -/

#guard pair.Conforms pairType
#guard (pair.setMemberAtPath? [1, 1] (i8 5)).any (·.Conforms pairType)
#guard (pair.memberAtPath? [1, 1]).any (·.Conforms (.of IntegerType { bitwidth := 8 }))
#guard (pair.setMemberAtPath? [1, 1] (i32 5)).isSome
#guard ¬ (pair.setMemberAtPath? [1, 1] (i32 5)).any (·.Conforms pairType)
#guard ¬ (pair.setMember? 0 (i8 5)).any (·.Conforms pairType)

example (v x : RuntimeValue) (ty t : TypeAttr) (path : List Nat) (hv : v.Conforms ty)
    (ht : ty.memberTypeAtPath? path = some t) (hx : x.Conforms t) :
    ∃ w, v.setMemberAtPath? path x = some w ∧ w.Conforms ty ∧ w.memberAtPath? path = some x := by
  obtain ⟨w, hw, hconforms⟩ := RuntimeValue.setMemberAtPath?_conforms hv ht hx
  exact ⟨w, hw, hconforms, RuntimeValue.memberAtPath?_eq_some_of_setMemberAtPath?_eq_some hw⟩

/-! ## Refinement

A record with a poison member is refined by the record with that member defined. A member read
from the first record is refined by the member read from the second. Writes of refining members
into refining records give refining records. -/

example : RuntimeValue.record #[i32Poison, i8 7] ⊒ .record #[i32 1, i8 7] := by
  simp [i32Poison, i32, Data.LLVM.Int.isRefinedBy_eq]

example : ∃ x', (RuntimeValue.record #[i32 1, i8 7]).member? 0 = some x' ∧ i32Poison ⊒ x' :=
  RuntimeValue.member?_mono (v := .record #[i32Poison, i8 7])
    (by simp [i32Poison, i32, Data.LLVM.Int.isRefinedBy_eq]) (by simp)

example (v v' x x' w : RuntimeValue) (path : List Nat) (hv : v ⊒ v') (hx : x ⊒ x')
    (hw : v.setMemberAtPath? path x = some w) :
    ∃ w', v'.setMemberAtPath? path x' = some w' ∧ w ⊒ w' ∧ w'.memberAtPath? path = some x' := by
  obtain ⟨w', hw', hrefines⟩ := RuntimeValue.setMemberAtPath?_mono hv hx hw
  exact ⟨w', hw', hrefines, RuntimeValue.memberAtPath?_eq_some_of_setMemberAtPath?_eq_some hw'⟩

example :
    ∃ w w', (RuntimeValue.record #[i32Poison, i8 7]).setMember? 1 (.int 8 .poison) = some w ∧
      (RuntimeValue.record #[i32 1, i8 7]).setMember? 1 (i8 5) = some w' ∧ w ⊒ w' := by
  simp [i32Poison, i32, i8, Data.LLVM.Int.isRefinedBy_eq]

example : ¬ RuntimeValue.record #[i32 1, i8 7] ⊒ .record #[i32Poison, i8 7] := by
  simp [i32Poison, i32, Data.LLVM.Int.isRefinedBy_eq]

/-! ## Simp and grind lemmas

With `simp` and with `grind`, a read at a rank-1 tensor is a read of its element array. A tensor
of rank 2 and an integer have no member. With `simp`, a value of each scalar constructor has no
member. `simp` computes the member types of LLVM array types, of LLVM struct types and of tensor
types. It needs `TensorType.numElements` for a tensor type with a literal shape. It reduces the
member type along a path of one position to the member type at that position.

With `grind`, a path that starts at a position with a member continues in that member. `grind`
computes the member types of the three kinds of aggregate types. A tensor and an integer do not
conform to one type. With the lemma for types without members, `grind` shows that a vector type
has no member types. With `setMemberAtPath?_eq_none_iff`, `simp` shows that a write fails along a
variable path where the read fails. -/

example (n i : Nat) (elems : Array RuntimeValue) :
    (RuntimeValue.tensor #[n] elems).member? i = elems[i]? := by
  simp

example (n i : Nat) (elems : Array RuntimeValue) :
    (RuntimeValue.tensor #[n] elems).member? i = elems[i]? := by
  grind

example (n m i : Nat) (elems : Array RuntimeValue) (x : RuntimeValue) :
    (RuntimeValue.tensor #[n, m] elems).member? i = none ∧
      (RuntimeValue.tensor #[n, m] elems).setMember? i x = none := by
  simp

example (n m i : Nat) (elems : Array RuntimeValue) (x : RuntimeValue) :
    (RuntimeValue.tensor #[n, m] elems).member? i = none ∧
      (RuntimeValue.tensor #[n, m] elems).setMember? i x = none := by
  grind

example (w i : Nat) (value : Data.LLVM.Int w) (x : RuntimeValue) :
    (RuntimeValue.int w value).member? i = none ∧
      (RuntimeValue.int w value).setMember? i x = none := by
  simp

example (w i : Nat) (value : Data.LLVM.Int w) (x : RuntimeValue) :
    (RuntimeValue.int w value).member? i = none ∧
      (RuntimeValue.int w value).setMember? i x = none := by
  grind

example (v x : RuntimeValue) (i : Nat) (hrecord : ∀ members, v ≠ .record members)
    (htensor : ∀ shape elems, v ≠ .tensor shape elems) :
    v.member? i = none ∧ v.setMember? i x = none := by
  cases v <;> simp_all

example (v x : RuntimeValue) (path : List Nat) (h : v.memberAtPath? path = none) :
    v.setMemberAtPath? path x = none := by
  simp [RuntimeValue.setMemberAtPath?_eq_none_iff, h]

example (v member x : RuntimeValue) (ty t : TypeAttr) (i : Nat) (path : List Nat)
    (hv : v.member? i = some member) (hty : ty.memberType? i = some t) :
    v.memberAtPath? (i :: path) = member.memberAtPath? path ∧
      v.setMemberAtPath? (i :: path) x = (member.setMemberAtPath? path x).bind (v.setMember? i) ∧
      ty.memberTypeAtPath? (i :: path) = t.memberTypeAtPath? path := by
  grind

example (n i : Nat) (elems : Array RuntimeValue) (x : RuntimeValue) (h : i < elems.size) :
    (RuntimeValue.tensor #[n] elems).setMember? i x =
      some (.tensor #[n] (elems.setIfInBounds i x)) := by
  simp [h]

example (t : LLVM.ArrayType) (i : Nat) (h : t.type.isType) (hi : i < t.size) :
    (TypeAttr.of LLVM.ArrayType t).memberType? i = some ⟨t.type, h⟩ := by
  simp [h, hi]

example (t : LLVM.StructType) (i : Nat) (hi : t.body.size ≤ i) :
    (TypeAttr.of LLVM.StructType t).memberType? i = none := by
  simp [hi]

example (t : TensorType) (i : Nat) (h : t.elementType.isType) (hrank : t.shape.size = 1)
    (hi : i < t.numElements) :
    (TypeAttr.of TensorType t).memberType? i = some ⟨t.elementType, h⟩ := by
  simp [h, hrank, hi]

example (n i : Nat) (elementType : Attribute) (h : elementType.isType) (hi : i < n) :
    (TypeAttr.of TensorType { shape := #[n], elementType }).memberType? i =
      some ⟨elementType, h⟩ := by
  simp [TensorType.numElements, h, hi]

example (ty : TypeAttr) (i : Nat) : ty.memberTypeAtPath? [i] = ty.memberType? i := by
  simp

example (t : VectorType) (i : Nat) : (TypeAttr.of VectorType t).memberType? i = none := by
  grind [TypeAttr.memberType?_eq_none_of_tensorLayout?_eq_none_of_forall_ne]

example (t : LLVM.StructType) (member : Attribute) (i : Nat) (h : member.isType)
    (hi : t.body[i]? = some member) :
    (TypeAttr.of LLVM.StructType t).memberType? i = some ⟨member, h⟩ := by
  grind

example (a : LLVM.ArrayType) (t : TensorType) (i : Nat) (ha : a.size ≤ i)
    (ht : t.shape.size ≠ 1) :
    (TypeAttr.of LLVM.ArrayType a).memberType? i = none ∧
      (TypeAttr.of TensorType t).memberType? i = none := by
  grind

example (shape : Array Nat) (elements : Array RuntimeValue) (value : Data.LLVM.Int 8)
    (type : TypeAttr) (h : (RuntimeValue.tensor shape elements).Conforms type) :
    ¬ (RuntimeValue.int 8 value).Conforms type := by
  grind

/-! Along paths of two and three positions, `grind` shows that a write fails where the read fails,
and that a read after a successful write returns the written value. At one position, `grind` shows
that a successful write keeps the member at another position. -/

example (v x : RuntimeValue) (i j : Nat) (h : v.memberAtPath? [i, j] = none) :
    v.setMemberAtPath? [i, j] x = none := by
  grind

example (v w x : RuntimeValue) (i j : Nat) (h : v.setMemberAtPath? [i, j] x = some w) :
    w.memberAtPath? [i, j] = some x := by
  grind

example (v x : RuntimeValue) (i j k : Nat) (h : v.memberAtPath? [i, j, k] = none) :
    v.setMemberAtPath? [i, j, k] x = none := by
  grind

example (v w x : RuntimeValue) (i j k : Nat) (h : v.setMemberAtPath? [i, j, k] x = some w) :
    w.memberAtPath? [i, j, k] = some x := by
  grind

example (v w x : RuntimeValue) (i j : Nat) (h : v.setMember? i x = some w) (hij : i ≠ j) :
    w.member? j = v.member? j := by
  grind

/-! The scalar types with member type equations are the types with a scalar arm in
`RuntimeValue.Conforms`. `simp` and `grind` show that each of them has no member types. -/

example (t : IntegerType) (i : Nat) : (TypeAttr.of IntegerType t).memberType? i = none := by
  simp

example (byte : LLVM.ByteType) (float : FloatType) (modArith : ModArithType) (index : IndexType)
    (register : RegisterType) (pointer : LLVM.PointerType) (vector : VectorType)
    (ioAddress : Io.AddressType) (felt : FeltType) (i : Nat) :
    (TypeAttr.of LLVM.ByteType byte).memberType? i = none ∧
      (TypeAttr.of FloatType float).memberType? i = none ∧
      (TypeAttr.of ModArithType modArith).memberType? i = none ∧
      (TypeAttr.of IndexType index).memberType? i = none ∧
      (TypeAttr.of RegisterType register).memberType? i = none ∧
      (TypeAttr.of LLVM.PointerType pointer).memberType? i = none ∧
      (TypeAttr.of VectorType vector).memberType? i = none ∧
      (TypeAttr.of Io.AddressType ioAddress).memberType? i = none ∧
      (TypeAttr.of FeltType felt).memberType? i = none := by
  simp

example (byte : LLVM.ByteType) (float : FloatType) (modArith : ModArithType) (index : IndexType)
    (register : RegisterType) (pointer : LLVM.PointerType) (vector : VectorType)
    (ioAddress : Io.AddressType) (felt : FeltType) (i : Nat) :
    (TypeAttr.of LLVM.ByteType byte).memberType? i = none ∧
      (TypeAttr.of FloatType float).memberType? i = none ∧
      (TypeAttr.of ModArithType modArith).memberType? i = none ∧
      (TypeAttr.of IndexType index).memberType? i = none ∧
      (TypeAttr.of RegisterType register).memberType? i = none ∧
      (TypeAttr.of LLVM.PointerType pointer).memberType? i = none ∧
      (TypeAttr.of VectorType vector).memberType? i = none ∧
      (TypeAttr.of Io.AddressType ioAddress).memberType? i = none ∧
      (TypeAttr.of FeltType felt).memberType? i = none := by
  grind

/-! ## Axioms

The lemmas about failing writes, reads after writes, monotonicity and conformance use only the
standard axioms. -/

/--
info: 'Veir.RuntimeValue.setMember?_eq_none_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMember?_eq_none_iff

/--
info: 'Veir.RuntimeValue.setMemberAtPath?_eq_none_iff' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMemberAtPath?_eq_none_iff

/--
info: 'Veir.RuntimeValue.member?_eq_some_of_setMember?_eq_some' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.member?_eq_some_of_setMember?_eq_some

/--
info: 'Veir.RuntimeValue.member?_eq_of_setMember?_eq_some_of_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.member?_eq_of_setMember?_eq_some_of_ne

/--
info: 'Veir.RuntimeValue.memberAtPath?_eq_some_of_setMemberAtPath?_eq_some' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.memberAtPath?_eq_some_of_setMemberAtPath?_eq_some

/--
info: 'Veir.RuntimeValue.memberAtPath?_eq_of_setMemberAtPath?_eq_some_of_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.memberAtPath?_eq_of_setMemberAtPath?_eq_some_of_ne

/--
info: 'Veir.RuntimeValue.member?_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.member?_mono

/--
info: 'Veir.RuntimeValue.setMember?_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMember?_mono

/--
info: 'Veir.RuntimeValue.memberAtPath?_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.memberAtPath?_mono

/--
info: 'Veir.RuntimeValue.setMemberAtPath?_mono' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMemberAtPath?_mono

/--
info: 'Veir.RuntimeValue.member?_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.member?_conforms

/--
info: 'Veir.RuntimeValue.setMember?_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMember?_conforms

/--
info: 'Veir.RuntimeValue.memberAtPath?_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.memberAtPath?_conforms

/--
info: 'Veir.RuntimeValue.setMemberAtPath?_conforms' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.setMemberAtPath?_conforms

/--
info: 'Veir.RuntimeValue.Conforms.exists_eq_tensor_of_tensorLayout?_eq_some' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms RuntimeValue.Conforms.exists_eq_tensor_of_tensorLayout?_eq_some

end Veir

end
