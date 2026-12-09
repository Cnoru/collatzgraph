import Collatz.Defs

namespace Collatz.S

/-- Dropping-side counterpart of `S0086` (no near-flat dropping short windows): assume every
`1 ≤ x ≤ 1.5·10^9` reaches 1. If the orbit of `n > 0` never reaches 1, then for every position
`i` and every window length `1 ≤ j ≤ 100000` with `T^[j] y < y` (`y = T^[i] n`), the window
drops by at least the factor `1 - 1/5000000`: `5000000 · T^[j] y ≤ 4999999 · y`. -/
def S0124 : Prop :=
  VerifiedUpTo 1500000000 →
    ∀ n : ℕ, 0 < n → ¬ Reaches T n 1 →
      ∀ i j : ℕ, 1 ≤ j → j ≤ 100000 → T^[j] (T^[i] n) < T^[i] n →
        5000000 * T^[j] (T^[i] n) ≤ 4999999 * T^[i] n

end Collatz.S
