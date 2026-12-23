module

import Veir.Dialects.LLZK.Felt.Field
import Veir.Dialects.LLZK.Felt.OpInfo

meta import Veir.Dialects.LLZK.Felt.OpInfo

namespace UnitTest.Felt

open Veir

/-! # The `felt` dialect: field names, canonical values and the interpreted operations -/

/-- The `felt` type of the field `name`. -/
def field (name : String) : FeltType := ⟨some name.toUTF8⟩

/-- The modulus of the field `babybear`. -/
def babybear : Nat := 2013265921

/--
The outcome of the interpreter on the `felt` operation `op` with `operands`, for `results` result
types in the field `name`.
-/
def interpOn (op : Veir.Felt) (properties : Felt.propertiesOf op) (name : String)
    (operands : Array RuntimeValue) (results : Nat) :
    Interp (Array RuntimeValue × Option ControlFlowAction) :=
  Felt.interpretOp' op properties (.replicate results (.of FeltType (field name))) operands #[]

/--
The value of the `felt` operation `op` on `operands`, for `results` result types in the field
`name`. It is `none` unless the interpreter succeeds with one value in that field.
-/
def runOn? (op : Veir.Felt) (properties : Felt.propertiesOf op) (name : String)
    (operands : Array RuntimeValue) (results : Nat := 1) : Option Nat :=
  match interpOn op properties name operands results with
  | .ok (#[.felt resultType value], none) => if resultType = field name then some value else none
  | _ => none

/--
The value of the `felt` operation `op` on `operands` in the field `name`, for `results` result
types in that field. It is `none` unless the interpreter succeeds with one value in that field.
-/
def run? (op : Veir.Felt) (properties : Felt.propertiesOf op) (name : String)
    (operands : Array Nat) (results : Nat := 1) : Option Nat :=
  runOn? op properties name (operands.map (.felt (field name))) results

/--
Whether the interpreter fails on the `felt` operation `op` with `operands`, for `results` result
types in the field `name`, with no operation to blame. That outcome is `Interp.fail none`, the lift
of `none` from `Option` to `Interp`. Undefined behaviour (`Interp.ub`) is a different outcome.
-/
def failsOn (op : Veir.Felt) (properties : Felt.propertiesOf op) (name : String)
    (operands : Array RuntimeValue) (results : Nat := 1) : Bool :=
  match interpOn op properties name operands results with
  | .fail none => true
  | _ => false

/--
Whether the interpreter fails on the `felt` operation `op` on `operands` in the field `name`, for
`results` result types in that field, with no operation to blame (`Interp.fail none`).
-/
def fails (op : Veir.Felt) (properties : Felt.propertiesOf op) (name : String)
    (operands : Array Nat) (results : Nat := 1) : Bool :=
  failsOn op properties name (operands.map (.felt (field name))) results

/-! ## A field without a built-in name has no modulus -/

#guard (FeltType.mk none).prime? = none
#guard (field "").prime? = none
#guard (field "BabyBear").prime? = none
#guard (field "babybear ").prime? = none

/-! ## The canonical values of a field are the numbers below its modulus -/

#guard (field "babybear").IsCanonical 0
#guard (field "babybear").IsCanonical (babybear - 1)
#guard ¬ (field "babybear").IsCanonical babybear
#guard ¬ (FeltType.mk none).IsCanonical 0
#guard ¬ (field "BabyBear").IsCanonical 0

/-! ## The interpreted operations reduce every operand, and the result is canonical -/

#guard run? .add () "babybear" #[babybear + 5, 2 * babybear + 7] = some 12
#guard run? .sub () "babybear" #[babybear + 3, 2 * babybear + 5] = some (babybear - 2)
#guard run? .sub () "babybear" #[5, 5] = some 0
#guard run? .mul () "babybear" #[babybear + 2, babybear - 1] = some (babybear - 2)
#guard run? .neg () "babybear" #[0] = some 0
#guard run? .neg () "babybear" #[babybear + 1] = some (babybear - 1)
#guard run? .const ⟨⟨-(babybear : Int) - 3, field "babybear"⟩⟩ "babybear" #[] = some (babybear - 3)

/-! ## The interpreter fails on an operation in a field without a modulus -/

#guard fails .add () "BabyBear" #[1, 2]
#guard fails .const ⟨⟨1, field "BabyBear"⟩⟩ "BabyBear" #[]

/-!
## The interpreter fails on an operand or a constant of another field

An operand or a constant must have the field type of the result, not only its modulus: `bn128` and
`bn254` are different field types with the same modulus.
-/

#guard failsOn .add () "babybear" #[.felt (field "babybear") 1, .felt (field "koalabear") 2]
#guard failsOn .add () "babybear" #[.felt (field "koalabear") 1, .felt (field "babybear") 2]
#guard failsOn .neg () "babybear" #[.felt (field "koalabear") 1]
#guard fails .const ⟨⟨1, field "koalabear"⟩⟩ "babybear" #[]
#guard (field "bn128").prime? = (field "bn254").prime?
#guard failsOn .add () "bn254" #[.felt (field "bn254") 1, .felt (field "bn128") 2]
#guard failsOn .add () "bn254" #[.felt (field "bn128") 1, .felt (field "bn254") 2]
#guard failsOn .neg () "bn254" #[.felt (field "bn128") 1]
#guard fails .const ⟨⟨1, field "bn128"⟩⟩ "bn254" #[]

/-! ## The interpreter fails on `neg` and `add` with the wrong number of operands or results -/

#guard fails .neg () "babybear" #[1, 2]
#guard fails .add () "babybear" #[1, 2, 3]
#guard fails .neg () "babybear" #[1] (results := 2)

/-! ## The interpreter fails on an operation that it does not compute -/

#guard fails .inv () "babybear" #[2]
#guard fails .uintdiv () "babybear" #[7, 2]

end UnitTest.Felt
