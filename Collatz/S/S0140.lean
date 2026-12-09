import Collatz.Defs

namespace Collatz.S

/-- Coefficient Stopping Time Conjecture with vanishing slack for large `n`, uniformly in the
length `k`: for every `r ≥ 1` there is `N` such that for every `n ≥ N` and every `k` with
`(r+1) · 3^a < r · 2^k` (i.e. `3^a / 2^k < r/(r+1)`; `a` = number of odd values among
`n, …, T^[k-1] n`), either the orbit drops below `n` at some step `j ≤ k`, or it repeats a value
within the first `k` steps (`T^[i] n = T^[j] n` for some `i < j ≤ k`). -/
def S0140 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ N : ℕ, ∀ n k : ℕ, N ≤ n →
    (r + 1) * 3 ^ (oddCount T n k) < r * 2 ^ k →
      (∃ j, j ≤ k ∧ T^[j] n < n) ∨ (∃ i j : ℕ, i < j ∧ j ≤ k ∧ T^[i] n = T^[j] n)

end Collatz.S
