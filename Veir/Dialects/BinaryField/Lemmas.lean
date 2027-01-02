module

public import Veir.Interpreter.Basic
import Veir.Data.LLVM.Int.Lemmas
import Veir.Data.BinaryField.Lemmas
import all Veir.Dialects.BinaryField.OpInfo
import all Veir.Dialects.BinaryField.Properties
import all Veir.IR.Attribute

/-!
# Lemmas about the `binary_field` dialect

The normalization check in the verifier of `binary_field.constant` agrees with
`IntegerAttr.isNormalized` at every positive degree. Reading the attribute dictionary of the
properties of `binary_field.pow` returns those properties. The attribute of the `exponent`
property is normalized for its type `ui64` at every exponent. The interpreter lemmas give the
result of each `binary_field` operation at a degree of at most `Binary_Field.maxDegree`. The
lemmas of `add` and `mul` take two operands of the result type, and those of `square`, `inv` and
`pow` take one. Every operation fails at a larger degree. `add` and `mul` do not depend on the
order of their operands.
-/

public section

open Veir.Data

namespace Veir

/-! ## Verifier -/

/--
For a positive `degree`, `Binary_Field.isNormalizedValue degree value` holds exactly when the
integer attribute `value : i<degree>` is normalized.
-/
theorem Binary_Field.isNormalizedValue_eq_isNormalized_of_pos {degree : Nat} (h : 0 < degree)
    (value : Int) :
    Binary_Field.isNormalizedValue degree value =
      (IntegerAttr.mk value (IntegerType.signless degree)).isNormalized := by
  have hpos : (0 : Int) < 2 ^ (degree - 1) := Int.pow_pos (by omega)
  simp only [Binary_Field.isNormalizedValue, IntegerAttr.isNormalized,
    IntegerAttr.normalizeValue, IntegerType.signless, Int.shiftRight_eq_div_pow,
    Int.natCast_pow, Int.cast_ofNat_Int, Int.ediv_eq_iff_of_pos hpos]
  grind [BitVec.toInt_lt, BitVec.le_toInt, BitVec.toInt_ofInt_eq_self]

/--
info: 'Veir.Binary_Field.isNormalizedValue_eq_isNormalized_of_pos' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binary_Field.isNormalizedValue_eq_isNormalized_of_pos

/--
`Binary_Field.fromAttrDict` reads the attribute dictionary that `Binary_Field.toAttrDict` builds
from the properties `props` of `pow`, and returns `props`.
-/
theorem Binary_Field.fromAttrDict_toAttrDict_pow (props : BinaryFieldPowProperties) :
    Binary_Field.fromAttrDict .pow (Binary_Field.toAttrDict .pow props) = .ok props := by
  simp only [Binary_Field.fromAttrDict, Binary_Field.toAttrDict,
    BinaryFieldPowProperties.fromAttrDict, BinaryFieldPowProperties.exponentAttr,
    integerProperty, Std.HashMap.getElem?_insert_self]
  simp [Std.HashMap.size_insert, bind, Except.bind, pure, Except.pure]

/--
info: 'Veir.Binary_Field.fromAttrDict_toAttrDict_pow' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Binary_Field.fromAttrDict_toAttrDict_pow

/--
The attribute of the `exponent` property is normalized for its type `ui64`, for every exponent.
-/
theorem BinaryFieldPowProperties.isNormalized_exponentAttr (props : BinaryFieldPowProperties) :
    props.exponentAttr.isNormalized := by
  grind [BinaryFieldPowProperties.exponentAttr, IntegerAttr.isNormalized,
    IntegerAttr.normalizeValue, IntegerType.unsigned]

/--
info: 'Veir.BinaryFieldPowProperties.isNormalized_exponentAttr' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BinaryFieldPowProperties.isNormalized_exponentAttr

/-! ## Interpreter -/

variable {n : Nat} {type : BinaryFieldType} {operands : Array RuntimeValue}
  {blockOperands : Array BlockPtr} {mem : MemoryState} {layout : DataLayout}

/- The simp set evaluates the interpreter and reads the result type, which the statements keep in
the form `TypeAttr.of`. -/
attribute [local simp] interpretOp' Binary_Field.interpretOp' Binary_Field.result?
  Binary_Field.binaryOp? Binary_Field.unaryOp? TypeAttr.of_def Attribute.of_def IsAttr.inject
attribute [-simp] Attribute.binaryFieldType_eq_of

/--
At a degree of at most `Binary_Field.maxDegree`, `binary_field.constant` returns the element whose
coefficients are the low bits of its `value` in two's complement.
-/
theorem interpretOp'_binary_field_constant (properties : BinaryFieldConstantProperties)
    (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .constant) properties #[.of BinaryFieldType type] operands
        blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.constant type.degree properties.value.value)], mem,
        none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_constant' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_constant

/-- Every `binary_field` operation fails at a degree above `Binary_Field.maxDegree`. -/
theorem interpretOp'_binary_field_eq_fail_of_maxDegree_lt (op : Binary_Field)
    (properties : propertiesOf (OpCode.binary_field op))
    (h : Binary_Field.maxDegree < type.degree) :
    interpretOp' (.binary_field op) properties #[.of BinaryFieldType type] operands blockOperands
      mem layout = .fail none := by
  simp [h]

/--
info: 'Veir.interpretOp'_binary_field_eq_fail_of_maxDegree_lt' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_eq_fail_of_maxDegree_lt

/--
At a degree of at most `Binary_Field.maxDegree`, `binary_field.add` returns the sum of its
operands, and poison if an operand is poison.
-/
theorem interpretOp'_binary_field_add (a b : LLVM.Int type.degree)
    (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .add) () #[.of BinaryFieldType type]
        #[.int type.degree a, .int type.degree b] blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.map₂ BinaryField.add a b)], mem, none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_add' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_add

/--
At a degree of at most `Binary_Field.maxDegree`, `binary_field.mul` returns the product of its
operands, and poison if an operand is poison.
-/
theorem interpretOp'_binary_field_mul (a b : LLVM.Int type.degree)
    (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .mul) () #[.of BinaryFieldType type]
        #[.int type.degree a, .int type.degree b] blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.map₂ (BinaryField.mul type.modulusTail) a b)], mem,
        none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_mul' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_mul

/--
At a degree of at most `Binary_Field.maxDegree`, `binary_field.square` returns the square of its
operand, and poison if the operand is poison.
-/
theorem interpretOp'_binary_field_square (a : LLVM.Int type.degree)
    (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .square) () #[.of BinaryFieldType type] #[.int type.degree a]
        blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.map (BinaryField.square type.modulusTail) a)], mem,
        none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_square' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_square

/--
At a degree `n` of at most `Binary_Field.maxDegree`, `binary_field.inv` returns
`Data.BinaryField.inv` of its operand `a`: the power `a ^ (2 ^ n - 2)`, and `0` at `0`. The
result is poison if the operand is poison. If the result type is `!binary_field.elem<n, f>` and
`x^n + f` is irreducible, that power is the inverse of every `a ≠ 0`. This theorem does not state
that, and this Lean module does not prove it.
-/
theorem interpretOp'_binary_field_inv (a : LLVM.Int type.degree)
    (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .inv) () #[.of BinaryFieldType type] #[.int type.degree a]
        blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.map (BinaryField.inv type.modulusTail) a)], mem,
        none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_inv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_inv

/--
At a degree of at most `Binary_Field.maxDegree`, `binary_field.pow` returns the power of its
operand with the `exponent` of the operation as a natural number. The result is poison if the
operand is poison.
-/
theorem interpretOp'_binary_field_pow (properties : BinaryFieldPowProperties)
    (a : LLVM.Int type.degree) (h : type.degree ≤ Binary_Field.maxDegree) :
    interpretOp' (.binary_field .pow) properties #[.of BinaryFieldType type]
        #[.int type.degree a] blockOperands mem layout =
      .ok (#[.int type.degree (LLVM.Int.map
        (BinaryField.pow type.modulusTail · properties.exponent.toNat) a)], mem, none) := by
  simp [Nat.not_lt.mpr h]

/--
info: 'Veir.interpretOp'_binary_field_pow' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_pow

/-- `binaryOp?` of a commutative function does not depend on the order of the operands. -/
private theorem Binary_Field.binaryOp?_comm {f : BitVec n → BitVec n → BitVec n}
    (hf : ∀ a b, f a b = f b a) (x y : RuntimeValue) :
    Binary_Field.binaryOp? n f #[x, y] = Binary_Field.binaryOp? n f #[y, x] := by
  cases x <;> cases y <;> simp only [Binary_Field.binaryOp?] <;> grind [LLVM.Int.map₂_comm]

/--
`binary_field.add` does not depend on the order of its two operands, for every pair of operands
and every array of result types, including those on which it fails.
-/
theorem interpretOp'_binary_field_add_comm {resultTypes : Array TypeAttr} (x y : RuntimeValue) :
    interpretOp' (.binary_field .add) () resultTypes #[x, y] blockOperands mem layout =
      interpretOp' (.binary_field .add) () resultTypes #[y, x] blockOperands mem layout := by
  simp only [interpretOp', Binary_Field.interpretOp', Binary_Field.result?,
    Binary_Field.binaryOp?_comm BinaryField.add_comm x y]

/--
info: 'Veir.interpretOp'_binary_field_add_comm' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_add_comm

/--
`binary_field.mul` does not depend on the order of its two operands, for every pair of operands
and every array of result types, including those on which it fails.
-/
theorem interpretOp'_binary_field_mul_comm {resultTypes : Array TypeAttr} (x y : RuntimeValue) :
    interpretOp' (.binary_field .mul) () resultTypes #[x, y] blockOperands mem layout =
      interpretOp' (.binary_field .mul) () resultTypes #[y, x] blockOperands mem layout := by
  simp only [interpretOp', Binary_Field.interpretOp', Binary_Field.result?,
    Binary_Field.binaryOp?_comm (BinaryField.mul_comm _) x y]

/--
info: 'Veir.interpretOp'_binary_field_mul_comm' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interpretOp'_binary_field_mul_comm

end Veir

end
