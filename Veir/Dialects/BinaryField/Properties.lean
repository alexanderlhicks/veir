module

public import Veir.IR.Attribute
public import Std.Data.HashMap

/-!
# Properties of the `binary_field` operations

The properties of `binary_field.constant` and `binary_field.pow`, read from an attribute
dictionary.
-/

namespace Veir

public section

/--
  Properties of the `binary_field.constant` operation.
-/
structure BinaryFieldConstantProperties where
  /-- The element: for `i` below the degree of the result type, the coefficient of `x^i` is bit
  `i` of the value in two's complement. -/
  value : IntegerAttr
deriving Inhabited, Repr, Hashable, DecidableEq

/-- Read the only property of the operation `opName`: an integer attribute under `key`. -/
private def integerProperty (opName key : String) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String IntegerAttr := do
  if attrDict.size > 1 then
    throw s!"{opName}: expected only '{key}' property, but got {attrDict.size} properties"
  let some attr := attrDict[key.toUTF8]?
    | throw s!"{opName}: missing '{key}' property"
  let .integerAttr intAttr := attr
    | throw s!"{opName}: expected '{key}' to be an integer attribute"
  return intAttr

def BinaryFieldConstantProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String BinaryFieldConstantProperties :=
  return { value := ← integerProperty "binary_field.constant" "value" attrDict }

/--
  Properties of the `binary_field.pow` operation.
-/
structure BinaryFieldPowProperties where
  /-- The exponent, an unsigned integer of 64 bits. Its attribute has the type `ui64`. -/
  exponent : BitVec 64
deriving Inhabited, Repr, Hashable, DecidableEq

def BinaryFieldPowProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String BinaryFieldPowProperties := do
  let exponent ← integerProperty "binary_field.pow" "exponent" attrDict
  if exponent.type ≠ IntegerType.unsigned 64 then
    throw s!"binary_field.pow: expected 'exponent' to have type ui64, but got {exponent.type}"
  return { exponent := BitVec.ofInt 64 exponent.value }

/-- The attribute of the `exponent` property: the exponent with the type `ui64`. -/
def BinaryFieldPowProperties.exponentAttr (props : BinaryFieldPowProperties) : IntegerAttr :=
  ⟨props.exponent.toNat, IntegerType.unsigned 64⟩

end

end Veir
