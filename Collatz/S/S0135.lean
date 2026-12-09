import Collatz.Defs

namespace Collatz.S

/-- Two-sided spacing on divergent tails, all window lengths: if the orbit of `n > 0` is
unbounded, then for every `J ≥ 2` there is a time `i0` such that for all `i ≥ i0` and all
`1 ≤ j ≤ J`, with `y = T^[i] n`, the ratio `T^[j] y / y` avoids the open band
`(1 - 1/J^15, 1 + 1/J^15)`: either `(J^15 + 1) · y ≤ J^15 · T^[j] y` or
`J^15 · T^[j] y ≤ (J^15 - 1) · y`. -/
def S0135 : Prop :=
  ∀ n : ℕ, 0 < n → (∀ M : ℕ, ∃ i, M < T^[i] n) →
    ∀ J : ℕ, 2 ≤ J → ∃ i0 : ℕ, ∀ i j : ℕ, i0 ≤ i → 1 ≤ j → j ≤ J →
      (J ^ 15 + 1) * T^[i] n ≤ J ^ 15 * T^[j] (T^[i] n) ∨
        J ^ 15 * T^[j] (T^[i] n) ≤ (J ^ 15 - 1) * T^[i] n

end Collatz.S
