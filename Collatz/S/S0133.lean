import Collatz.Defs

namespace Collatz.S

/-- All-length, unconditional rising-side spacing lemma (S0086 method without `VerifiedUpTo`):
for `y > 0` and a window length `j ≥ 2`, if the window does not drop (`y ≤ T^[j] y`) but rises
by less than the factor `1 + 1/j^14` (`j^14 · T^[j] y < (j^14 + 1) · y`), then the window passes
through a small odd value: some `T^[i] y` with `i < j` is odd and `< j^15`. -/
def S0133 : Prop :=
  ∀ y j : ℕ, 0 < y → 2 ≤ j → y ≤ T^[j] y → j ^ 14 * T^[j] y < (j ^ 14 + 1) * y →
    ∃ i, i < j ∧ T^[i] y % 2 = 1 ∧ T^[i] y < j ^ 15

end Collatz.S
