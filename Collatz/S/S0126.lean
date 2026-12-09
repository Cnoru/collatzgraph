import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- The carry-less world with multiplier `57` (`x^5+x^4+x^3+1`, whose low part
`x^4+x^3+1` is irreducible) has no cycle at all among positive numbers: no `n > 0` satisfies
`(CLG 57)^[p] n = n` for any `p > 0`. Equivalently, every positive orbit is unbounded. -/
def S0126 : Prop :=
  ∀ n p : ℕ, 0 < n → 0 < p → (CLG 57)^[p] n ≠ n

end Collatz.S
