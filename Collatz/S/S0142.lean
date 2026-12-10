import Collatz.Defs

namespace Collatz.S

/-- Tight dichotomy behind the quantitative Rozier–Terracol construction (`S0077` with the
extra information its proof produces). If `m > 0` never drops below itself
(`m ≤ T^[i] m` for all `i`), then either
(A) `m` has a short coefficient-stopping failure: some `k ≤ (4m)^20` with `3^(q_k) < 2^k`, or
(B) `m` has a TIGHT prefix: some `k ≥ 1` and `e` with `k + e ≤ (4m)^20`,
`3^(q_k) < 2^(k+e)` and `3m · 2^(k+e) ≤ (3m+1) · 3^(q_k)`, i.e.
`1 < 2^(k+e) / 3^(q_k) ≤ 1 + 1/(3m)`.
Here `q_k = oddCount T m k` is the number of odd values among `m, …, T^[k-1] m`. -/
def S0142 : Prop :=
  ∀ m : ℕ, 0 < m → (∀ i, m ≤ T^[i] m) →
    (∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ (oddCount T m k) < 2 ^ k) ∨
    (∃ k e : ℕ, 1 ≤ k ∧ k + e ≤ (4 * m) ^ 20 ∧
      3 ^ (oddCount T m k) < 2 ^ (k + e) ∧
      3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k))

end Collatz.S
