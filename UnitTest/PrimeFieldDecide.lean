module

import Veir.Data.PrimeField

namespace UnitTest.PrimeFieldDecide

open Veir.Data

/-! # `decide` proves `IsPrime` in a Lean module that imports `PrimeField` without `import all` -/

-- The `Decidable` instance reduces only if `IsPrime.noDivisor` is `@[expose]`
example : IsPrime 7 ∧ ¬ IsPrime 9 := by decide

end UnitTest.PrimeFieldDecide
