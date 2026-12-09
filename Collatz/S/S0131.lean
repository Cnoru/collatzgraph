import Collatz.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace Collatz.S

open BigOperators

/-- Harmonic sum of a divergent orbit, with decay in its floor. If `n > 0` has an unbounded
orbit and every orbit value is at least `32^m`, then for every `N` the reciprocal sum
`∑_{t<N} 1 / T^[t] n` is at most `1440 · (15/16)^m`. (For `m = 0` this is the absolute
bound `1440`, valid for every divergent orbit; it is the visit-count lemma of `P/S0048`
summed over the shells `[32^(k-1), 32^k)`, `k > m`.) -/
def S0131 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ B : ℕ, ∃ j, B < T^[j] n) →
    ∀ m N : ℕ, (∀ t : ℕ, 32 ^ m ≤ T^[t] n) →
      ∑ t ∈ Finset.range N, (1 : ℝ) / (T^[t] n : ℝ) ≤ 1440 * (15 / 16 : ℝ) ^ m

end Collatz.S
