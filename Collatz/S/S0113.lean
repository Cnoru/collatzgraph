import Collatz.Defs
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.S

/-- Legendre regime of CST failures: if `n ≥ 2`, `2k² ≤ n`, `3^a < 2^k` (`a` = number of odd
values among `n, …, T^[k-1] n`) and the orbit does not go below `n` within `k` steps, then
`k/a` equals some continued-fraction convergent `p_i/q_i` of `log₂ 3 = log 3 / log 2`, and
`n ≤ q_i · q_{i+1}` (denominators of the convergents `i` and `i+1`). -/
def S0113 : Prop :=
  ∀ n k : ℕ, 2 ≤ n → 2 * k ^ 2 ≤ n → 3 ^ (oddCount T n k) < 2 ^ k →
    (∀ j, j ≤ k → n ≤ T^[j] n) →
    ∃ i : ℕ, ((k : ℚ) / (oddCount T n k : ℚ)) = (Real.log 3 / Real.log 2).convergent i ∧
      n ≤ ((Real.log 3 / Real.log 2).convergent i).den *
        ((Real.log 3 / Real.log 2).convergent (i + 1)).den

end Collatz.S
