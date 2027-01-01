module

public import Veir.Dialects.BinaryField.OpInfo
import all Veir.Dialects.BinaryField.OpInfo
import all Veir.Dialects.BinaryField.Properties
import all Veir.IR.Attribute

/-!
# Lemmas about the `binary_field` dialect

The normalization check in the verifier of `binary_field.constant` agrees with
`IntegerAttr.isNormalized` at every positive degree. Reading the attribute dictionary of the
properties of `binary_field.pow` returns those properties. The attribute of the `exponent`
property is normalized for its type `ui64` at every exponent.
-/

public section

namespace Veir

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

end Veir

end
