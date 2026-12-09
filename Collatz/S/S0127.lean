import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- The carry-less world with multiplier `27` (`x^4+x^3+x+1`, whose low part `x^3+x+1` is
irreducible) has a positive periodic point: some `n > 0` and `p > 0` with
`(CLG 27)^[p] n = n`. -/
def S0127 : Prop :=
  ∃ n p : ℕ, 0 < n ∧ 0 < p ∧ (CLG 27)^[p] n = n

end Collatz.S
