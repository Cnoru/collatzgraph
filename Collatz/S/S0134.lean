import Collatz.Defs

namespace Collatz.S

/-- All-length, unconditional dropping-side spacing lemma: for `y > 0` and a window length
`j ≥ 2`, if the window drops (`T^[j] y < y`) but by less than the factor `1 - 1/j^15`
(`(j^15 - 1) · y < j^15 · T^[j] y`), then the window passes through a small odd value:
some `T^[i] y` with `i < j` is odd and `< j^16`. -/
def S0134 : Prop :=
  ∀ y j : ℕ, 0 < y → 2 ≤ j → T^[j] y < y → (j ^ 15 - 1) * y < j ^ 15 * T^[j] y →
    ∃ i, i < j ∧ T^[i] y % 2 = 1 ∧ T^[i] y < j ^ 16

end Collatz.S
