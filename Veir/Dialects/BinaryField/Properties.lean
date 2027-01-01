module

public import Veir.IR.Attribute
public import Std.Data.HashMap

/-!
# Properties of the `binary_field` operations

The properties of `binary_field.constant`, read from an attribute dictionary.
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

def BinaryFieldConstantProperties.fromAttrDict (attrDict : Std.HashMap ByteArray Attribute) :
    Except String BinaryFieldConstantProperties := do
  if attrDict.size > 1 then
    throw <| "binary_field.constant: expected only 'value' property, " ++
      s!"but got {attrDict.size} properties"
  let some attr := attrDict["value".toUTF8]?
    | throw "binary_field.constant: missing 'value' property"
  let .integerAttr intAttr := attr
    | throw s!"binary_field.constant: expected 'value' to be an integer attribute, but got {attr}"
  return { value := intAttr }

end

end Veir
