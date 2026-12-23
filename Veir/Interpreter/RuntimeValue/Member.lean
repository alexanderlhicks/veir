module

public import Veir.Interpreter.RuntimeValue.Basic

/-!
# Members of aggregate runtime values

An aggregate runtime value is a record or a rank-1 tensor. Its members are the members of the
record or the elements of the tensor, and a position is the index of a member. A read returns a
member. A write returns a copy of the aggregate that holds a given value at one position, and the
original value does not change.

* `RuntimeValue.member?` and `RuntimeValue.setMember?` read and write the member at one position.
* `RuntimeValue.memberAtPath?` and `RuntimeValue.setMemberAtPath?` read and write along a path,
  a list of positions that descends through nested aggregates.
* `TypeAttr.memberType?` and `TypeAttr.memberTypeAtPath?` give the type of the member at a
  position or a path, for the types of aggregate values.

A tensor of rank 0, or of rank 2 or more, has no positions. Its elements are not members.

The lemmas about these functions are in `Veir.Interpreter.RuntimeValue.MemberLemmas`, and their
monotonicity with respect to refinement is in `Veir.Interpreter.Refinement.Lemmas`.
-/

public section

namespace Veir

/--
  The member at position `i` of an aggregate value: member `i` of a record, or element `i` of a
  rank-1 tensor. The positions of a rank-1 tensor are the indices of its element array. The read
  does not consult the entry of its shape. That entry is the number of elements in every tensor
  that conforms to a type.

  The result is `none` when `i` is not a position of `v`. A scalar and a tensor whose rank is
  not 1 have no positions, so for them the result is `none` at every `i`.
-/
def RuntimeValue.member? (v : RuntimeValue) (i : Nat) : Option RuntimeValue :=
  match v with
  | .record members => members[i]?
  | .tensor shape elems => if shape.size = 1 then elems[i]? else none
  | _ => none

/--
  The aggregate value that holds `x` at position `i` and the members of `v` at every other
  position. A record keeps its number of members, and a tensor keeps its shape and its number of
  elements. The write does not check the type of `x` against the member of `v` at position `i`.

  The result is `none` exactly when `v.member? i` is `none`.
-/
def RuntimeValue.setMember? (v : RuntimeValue) (i : Nat) (x : RuntimeValue) :
    Option RuntimeValue :=
  match v with
  | .record members =>
    if i < members.size then some (.record (members.setIfInBounds i x)) else none
  | .tensor shape elems =>
    if shape.size = 1 ∧ i < elems.size then some (.tensor shape (elems.setIfInBounds i x))
    else none
  | _ => none

/--
  The member that `path` reaches in `v`. The empty path reaches `v` itself. The path `i :: path`
  reaches what `path` reaches in member `i` of `v`.

  The result is `none` when a position of the path is not a position of the value that it indexes.
-/
def RuntimeValue.memberAtPath? (v : RuntimeValue) : List Nat → Option RuntimeValue
  | [] => some v
  | i :: path => (v.member? i).bind (·.memberAtPath? path)

/--
  The value `v` with `x` written at the member that `path` reaches. The empty path reaches `v`
  itself, so the result is `x`. For the path `i :: path`, the write takes member `i` of `v`,
  writes `x` along `path` in that member, and writes the result at position `i` of `v`.

  The result is `none` exactly when `v.memberAtPath? path` is `none`.
-/
def RuntimeValue.setMemberAtPath? (v : RuntimeValue) (path : List Nat) (x : RuntimeValue) :
    Option RuntimeValue :=
  match path with
  | [] => some x
  | i :: path => do
    let member ← v.member? i
    v.setMember? i (← member.setMemberAtPath? path x)

/--
  The type of the member at position `i` in the values of the type `ty`. For an LLVM struct type
  it is member type `i` of the body. For a type with a rank-1 tensor layout
  (`Attribute.tensorLayout?`) it is the element type, when `i` is less than the number of
  elements.

  The result is `none` when `i` is out of range, and when the attribute found is not a type. It is
  also `none` for every other type, including a type whose tensor layout has a rank other than 1.
-/
def TypeAttr.memberType? (ty : TypeAttr) (i : Nat) : Option TypeAttr :=
  match ty.val with
  | .llvmStructType structType =>
    structType.body[i]?.bind fun member => if h : member.isType then some ⟨member, h⟩ else none
  | type =>
    type.tensorLayout?.bind fun layout =>
      if layout.shape.size = 1 ∧ i < layout.numElements then
        if h : layout.elementType.isType then some ⟨layout.elementType, h⟩ else none
      else none

/--
  The type of the member that `path` reaches in the values of the type `ty`, by
  `TypeAttr.memberType?` at each position of the path. The empty path gives `ty`.

  The result is `none` when `TypeAttr.memberType?` is `none` at a position of the path.
-/
def TypeAttr.memberTypeAtPath? (ty : TypeAttr) : List Nat → Option TypeAttr
  | [] => some ty
  | i :: path => (ty.memberType? i).bind (·.memberTypeAtPath? path)

end Veir

end
