import Collatz.Defs

namespace Collatz.S

/-- Tight head dip at threshold 1.5e9. Let `m > 1500000000` be odd and `k`, `e` be such that
every prefix of the orbit of `m` up to length `k` is odd-heavy (`2^i ≤ 3^(q_i)` for all
`i ≤ k`), `k + e ≤ (4m)^20`, and the prefix of length `k` is tight:
`3^(q_k) < 2^(k+e)` and `3m · 2^(k+e) ≤ (3m+1) · 3^(q_k)`.
Then the orbit of `m` goes below `m` within the first `k` steps: `T^[i] m < m` for some `i < k`.
(`q_i = oddCount T m i` is the number of odd values among `m, …, T^[i-1] m`.) -/
def S0143 : Prop :=
  ∀ m k e : ℕ, m % 2 = 1 → 1500000000 < m →
    (∀ i, i ≤ k → 2 ^ i ≤ 3 ^ (oddCount T m i)) →
    k + e ≤ (4 * m) ^ 20 →
    3 ^ (oddCount T m k) < 2 ^ (k + e) →
    3 * m * 2 ^ (k + e) ≤ (3 * m + 1) * 3 ^ (oddCount T m k) →
    ∃ i, i < k ∧ T^[i] m < m

end Collatz.S
