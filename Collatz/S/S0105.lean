import Collatz.Defs

namespace Collatz.S

/-- Head-minimal dip at threshold 1.5e9: for every odd `m > 1500000000` and all `e j`, if the
segment of length `j` starting at `2^e · m` is paradoxical (`3^q < 2^j` with `q` = number of
odd values among its first `j` terms, and `T^[j] (2^e m) ≥ 2^e m`), then some odd term
`T^[i] (2^e m)` with `i < j` is strictly smaller than `m`. -/
def S0105 : Prop :=
  ∀ m e j : ℕ, m % 2 = 1 → 1500000000 < m →
    3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j → 2 ^ e * m ≤ T^[j] (2 ^ e * m) →
    ∃ i, i < j ∧ T^[i] (2 ^ e * m) % 2 = 1 ∧ T^[i] (2 ^ e * m) < m

end Collatz.S
