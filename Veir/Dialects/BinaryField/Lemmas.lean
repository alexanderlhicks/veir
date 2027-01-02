module

public import Veir.Interpreter.Basic
import all Veir.Dialects.BinaryField.OpInfo
import all Veir.Dialects.BinaryField.Properties
import all Veir.IR.Attribute

/-!
# Lemmas about the `binary_field` dialect

The normalization check in the verifier of `binary_field.constant` agrees with
`IntegerAttr.isNormalized` at every positive degree. Reading the attribute dictionary of the
properties of `binary_field.pow` returns those properties. The attribute of the `exponent`
property is normalized for its type `ui64` at every exponent. The interpreter lemmas give the
result of `binary_field.constant` at a degree of at most `Binary_Field.maxDegree`. Every
operation fails at a larger degree.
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

variable {type : BinaryFieldType} {operands : Array RuntimeValue} {blockOperands : Array BlockPtr}
  {mem : MemoryState} {layout : DataLayout}

/- The simp set evaluates the interpreter and reads the result type, which the statements keep in
the form `TypeAttr.of`. -/
attribute [local simp] interpretOp' Binary_Field.interpretOp' Binary_Field.result?
  TypeAttr.of_def Attribute.of_def IsAttr.inject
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

end Veir

end
