import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Divergence = summable inverse parity coefficient. For `n > 0`, the orbit of `n` is
unbounded if and only if the partial sums `∑_{t<N} 2^t / 3^(a_t)` are bounded (i.e. the series
converges), where `a_t = oddCount T n t` is the number of odd values among
`n, T n, …, T^[t-1] n`. This mentions only the parity sequence of `n`, never the orbit values.
In particular a divergent orbit has `3^(a_t) / 2^t → ∞` (its parity walk tends to `+∞`). -/
def S0130 : Prop :=
  ∀ n : ℕ, 0 < n →
    ((∀ B : ℕ, ∃ j, B < T^[j] n) ↔
      ∃ C : ℝ, ∀ N : ℕ,
        ∑ t ∈ Finset.range N, (2 : ℝ) ^ t / (3 : ℝ) ^ (oddCount T n t) ≤ C)

end Collatz.S
