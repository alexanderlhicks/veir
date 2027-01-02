module

public import Veir.IR.Simp
public import Veir.IR.OpInfo
public import Veir.Verifier.Basic
public import Veir.Dialects.BinaryField.Properties
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
public import Veir.Data.BinaryField.Basic
meta import Veir.Meta.OpCode

/-!
# The `binary_field` dialect

The operations on the elements of a type `!binary_field.elem<n, f>`, the ring
`GF(2)[x]/(x^n + f)`. `constant` has no operands, and its `value` of type `i<n>` holds the
coefficients of the element that it returns. `add` and `mul` take two elements of one type and
return their sum and their product. `square`, `inv` and `pow` take one element `a` and return
`a ^ 2`, `a ^ (2 ^ n - 2)` and `a ^ e`, where `e` is the `exponent` of `pow`, of type `ui64`.
`inv` returns `0` at `0`. If `x^n + f` is irreducible, `a ^ (2 ^ n - 2)` is the inverse of every
`a ≠ 0`. This Lean module does not prove that. Each of these five operations returns an element
of the type of its operands.

This file defines the opcodes, their flags, their verifier and their interpreter. A runtime value
of the type is an integer of bitwidth `n` whose bit `i` is the coefficient of `x^i`, or poison.
The verifier accepts the types of degree 1 to `Binary_Field.maxDegree`. The interpreter fails on
a larger degree as well, since a caller can run it without the verifier. Its arms of `add`,
`mul`, `square`, `inv` and `pow` compute with `Veir.Data.BinaryField`.
-/

open Veir.Data

namespace Veir

public section

/-- The opcodes of the `binary_field` dialect. -/
@[opcodes]
inductive Binary_Field where
/-- The sum of two operands. The operands and the result are of one binary-field type. -/
| add
/-- No operands and one result of a binary-field type. The `value` property holds the element. -/
| constant
/-- The power `a ^ (2 ^ n - 2)` of the operand `a` of a type `!binary_field.elem<n, f>`, and `0`
at `0`. If `x^n + f` is irreducible, that power is the inverse of every `a ≠ 0`. This Lean module
does not prove that. The operand and the result are of one binary-field type. -/
| inv
/-- The product of two operands. The operands and the result are of one binary-field type. -/
| mul
/-- The power of the operand with the exponent that the `exponent` property holds. The operand
and the result are of one binary-field type. -/
| pow
/-- The square of the operand. The operand and the result are of one binary-field type. -/
| square
deriving Inhabited, Repr, Hashable, DecidableEq

@[expose, implicit_reducible, single_eq, properties_of]
def Binary_Field.propertiesOf (op : Binary_Field) : Type :=
match op with
| .constant => BinaryFieldConstantProperties
| .pow => BinaryFieldPowProperties
| .add | .inv | .mul | .square => Unit

@[single_eq]
def Binary_Field.fromAttrDict
    (op : Binary_Field) (attrDict : Std.HashMap ByteArray Attribute) :
    Except String (Binary_Field.propertiesOf op) :=
  match op with
  | .constant => BinaryFieldConstantProperties.fromAttrDict attrDict
  | .pow => BinaryFieldPowProperties.fromAttrDict attrDict
  | .add => expectNoProperties "binary_field.add" attrDict
  | .inv => expectNoProperties "binary_field.inv" attrDict
  | .mul => expectNoProperties "binary_field.mul" attrDict
  | .square => expectNoProperties "binary_field.square" attrDict

@[single_eq]
def Binary_Field.toAttrDict
    (op : Binary_Field) (props : Binary_Field.propertiesOf op) :
    Std.HashMap ByteArray Attribute :=
  match op with
  | .constant =>
    (Std.HashMap.emptyWithCapacity 1).insert
      "value".toUTF8 (Attribute.integerAttr props.value)
  | .pow =>
    (Std.HashMap.emptyWithCapacity 1).insert
      "exponent".toUTF8 (Attribute.integerAttr props.exponentAttr)
  | .add | .inv | .mul | .square => Std.HashMap.emptyWithCapacity 0

@[get_effects]
def Binary_Field.getEffects
    (_op : Binary_Field) (_props : Binary_Field.propertiesOf _op) : MemoryEffects :=
  .none

@[single_eq]
def Binary_Field.isCommutative : Binary_Field → Bool
  | .add | .mul => true
  | .constant | .inv | .pow | .square => false

@[single_eq]
def Binary_Field.isConstantLike : Binary_Field → Bool
  | .constant => true
  | .add | .inv | .mul | .pow | .square => false

def Binary_Field.hasSSADominance (_op : Binary_Field) (_index : Nat) : Bool :=
  true

#generate_dialect Binary_Field

instance : IsOpCode Binary_Field where
  fromName := Binary_Field.fromName
  name := Binary_Field.name
  propertiesOf := Binary_Field.propertiesOf
  fromAttrDict := Binary_Field.fromAttrDict
  toAttrDict := Binary_Field.toAttrDict

/--
The largest degree of a binary-field type that the verifier and the interpreter of the
`binary_field` operations accept, `2 ^ 24 - 1`. The `value` of `constant` has type `i<n>` at
degree `n`, and MLIR integer types have a width of at most `2 ^ 24 - 1`. The interpreter
represents an element of degree `n` as an integer of bitwidth `n`. It fails on a larger degree
before it computes `2 ^ n`.
-/
@[expose]
def Binary_Field.maxDegree : Nat :=
  2 ^ 24 - 1

/--
Verify that a type is a binary-field element type of a degree from 1 to `Binary_Field.maxDegree`.
-/
def TypeAttr.verifyBinaryFieldType (ty : TypeAttr) (msg : String) :
    Except String BinaryFieldType :=
  match ty.val with
  | .binaryFieldType type => do
    if type.degree = 0 then
      throw s!"{msg} of positive degree, but found {type} instead"
    if type.degree > Binary_Field.maxDegree then
      throw s!"{msg} of degree at most {Binary_Field.maxDegree}, but found {type} instead"
    pure type
  | type => throw s!"{msg}, but found {type} instead"

/-- Verify an operation with two operands: two operands and one result, all of one binary-field
type of a degree from 1 to `Binary_Field.maxDegree`, and no regions or successors. -/
def OperationPtr.verifyBinaryFieldBinOp {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 2 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType ← op.verifyOperandTypesMatch ctx 0 1
    s!"{instrName}: Expected operands to have the same type"
  let _ ← operandType.verifyBinaryFieldType
    s!"{instrName}: Expected operands to have BinaryFieldType"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

/-- Verify an operation with one operand: one operand and one result of one binary-field type of
a degree from 1 to `Binary_Field.maxDegree`, and no regions or successors. -/
def OperationPtr.verifyBinaryFieldUnOp {OpInfo : Type} [IsOpCode OpInfo]
    (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 1 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let operandType := (op.getOperand! ctx.raw 0).getType! ctx.raw
  let _ ← operandType.verifyBinaryFieldType
    s!"{instrName}: Expected operand to have BinaryFieldType"
  op.verifyResultTypeMatches ctx operandType
    s!"{instrName}: Expected result type to match operand type"

/--
Whether `value` is normalized for the signless integer type `i<degree>` of a positive `degree`.
The normalized values of `i1` are 0 and 1. For a wider type, they are at least
`-2 ^ (degree - 1)` and below `2 ^ (degree - 1)`. The function shifts `value` and does not
compute `2 ^ degree`.
-/
def Binary_Field.isNormalizedValue (degree : Nat) (value : Int) : Bool :=
  -- `high` is `value / 2 ^ (degree - 1)` rounded down. Thus `high = 0` means
  -- `0 ≤ value < 2 ^ (degree - 1)`, and `high = -1` means `-2 ^ (degree - 1) ≤ value < 0`.
  -- For `i1`, `high = 1` means `value = 1`.
  let high := value >>> (degree - 1)
  high = 0 || high = if degree = 1 then 1 else -1

/--
Verify `binary_field.constant`. The operation has no operands, regions or successors, and one
result of a binary-field type of a degree `n` from 1 to `Binary_Field.maxDegree`. Its `value` has
type `i<n>` and is normalized.
-/
def OperationPtr.verifyBinaryFieldConstantOp {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Binary_Field] (op : OperationPtr) (ctx : WfIRContext OpInfo)
    (opIn : op.InBounds ctx.raw) : Except String PUnit := do
  op.verifyPlainOpCounts ctx opIn 0 1
  let instrName := String.fromUTF8! (IsOpCode.name (op.getOpType ctx.raw opIn))
  let type ← ((op.getResult 0).getType! ctx.raw).verifyBinaryFieldType
    s!"{instrName}: Expected result to have BinaryFieldType"
  let value := (op.getProperties! ctx.raw Binary_Field.constant).value
  let valueType := IntegerType.signless type.degree
  if value.type ≠ valueType then
    throw s!"{instrName}: Expected 'value' to have type {valueType}, but found {value.type} instead"
  unless Binary_Field.isNormalizedValue type.degree value.value do
    throw s!"{instrName}: value {value.value} is not normalized for {valueType}"

/--
Verify the local invariants of a `binary_field` operation in any operation-info type containing
the `binary_field` dialect.
-/
@[single_eq]
def Binary_Field.verifyLocalInvariants {OpInfo : Type} [IsOpCode OpInfo]
    [HasDialect OpInfo Binary_Field] (opType : Binary_Field) (op : OperationPtr)
    (ctx : WfIRContext OpInfo) (opIn : op.InBounds ctx.raw) : Except String PUnit :=
  match opType with
  | .add | .mul => op.verifyBinaryFieldBinOp ctx opIn
  | .inv | .pow | .square => op.verifyBinaryFieldUnOp ctx opIn
  | .constant => op.verifyBinaryFieldConstantOp ctx opIn

/--
Apply `f` to the one operand, an integer of bitwidth `n`. The result is poison if the operand is
poison. The operation fails on any other operands.
-/
private def Binary_Field.unaryOp? (n : Nat) (f : BitVec n → BitVec n)
    (operands : Array RuntimeValue) : Option (LLVM.Int n) := do
  let [RuntimeValue.int n' operand] := operands.toList | none
  if h : n' = n then return LLVM.Int.map f (operand.cast h) else none

/--
Apply `f` to the two operands, integers of bitwidth `n`. The result is poison if an operand is
poison. The operation fails on any other operands.
-/
private def Binary_Field.binaryOp? (n : Nat) (f : BitVec n → BitVec n → BitVec n)
    (operands : Array RuntimeValue) : Option (LLVM.Int n) := do
  let [RuntimeValue.int n₁ lhs, RuntimeValue.int n₂ rhs] := operands.toList | none
  if h : n₁ = n ∧ n₂ = n then
    return LLVM.Int.map₂ f (lhs.cast h.left) (rhs.cast h.right)
  else
    none

/--
The result of a `binary_field` operation on the elements of `type`, or `none` if the operation
fails. `constant` is the element whose coefficients are the low bits of its `value`. `add`,
`mul`, `square`, `inv` and `pow` are the functions of these names in `Data.BinaryField`. The last
four take the modulus tail of `type`, and `pow` takes its `exponent` as a natural number. Their
result is poison if an operand is poison. `add` and `mul` fail if their operands are not two
integers of bitwidth `type.degree`. `square`, `inv` and `pow` fail if their operands are not one
such integer.
-/
private def Binary_Field.result? (opType : Binary_Field) (properties : propertiesOf opType)
    (type : BinaryFieldType) (operands : Array RuntimeValue) : Option (LLVM.Int type.degree) :=
  match opType with
  | .constant => some (LLVM.Int.constant type.degree properties.value.value)
  | .add => Binary_Field.binaryOp? type.degree BinaryField.add operands
  | .mul => Binary_Field.binaryOp? type.degree (BinaryField.mul type.modulusTail) operands
  | .square => Binary_Field.unaryOp? type.degree (BinaryField.square type.modulusTail) operands
  | .inv => Binary_Field.unaryOp? type.degree (BinaryField.inv type.modulusTail) operands
  | .pow =>
    Binary_Field.unaryOp? type.degree
      (BinaryField.pow type.modulusTail · properties.exponent.toNat) operands

/--
Interpret a `binary_field` operation on the elements of its result type
`!binary_field.elem<n, f>`. The operation fails unless it has exactly one result type, a
binary-field type of a degree `n` of at most `Binary_Field.maxDegree`. The check runs before any
arm, so no arm computes `2 ^ n` for a larger `n`. `constant` returns one integer of bitwidth `n`,
the low `n` bits of its `value` in two's complement. `add` and `mul` return one integer of
bitwidth `n`, the sum and the product of their two operands in `Data.BinaryField`. `square`, `inv`
and `pow` return one integer of bitwidth `n`. For the operand `a`, they return the powers `a ^ 2`,
`a ^ (2 ^ n - 2)` with `0` at `0`, and `a ^ e` for the `exponent` `e`. Each of the five returns
poison if an operand is poison.
-/
@[single_eq]
def Binary_Field.interpretOp' (opType : Binary_Field) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue)
    (_blockOperands : Array BlockPtr) :
    Interp (Array RuntimeValue × Option ControlFlowAction) := do
  let [⟨.binaryFieldType type, _⟩] := resultTypes.toList | none
  if type.degree > Binary_Field.maxDegree then none
  let result ← Binary_Field.result? opType properties type operands
  return (#[.int type.degree result], none)

instance : HasOpInfo Binary_Field where
  verifyLocalInvariants := Binary_Field.verifyLocalInvariants
  getEffects := Binary_Field.getEffects
  isConstantLike := Binary_Field.isConstantLike
  isCommutative := Binary_Field.isCommutative
  hasSSADominance := Binary_Field.hasSSADominance

end

end Veir
