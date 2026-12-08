import Collatz.Defs
import Collatz.Goal

namespace Collatz.S

/-- Head-minimal dip form of Rozier–Terracol Cor. 3.3 (generalizes `S0068`). For any `C`:
if every `1 ≤ n ≤ C` reaches 1, and for every odd `m > C` every paradoxical segment starting
at `2^e · m` (`3^q < 2^j`, `q` = number of odd values among the first `j` terms, and
`T^[j] (2^e m) ≥ 2^e m`) has some odd term strictly below `m`, then every positive integer
reaches 1. Only segments whose start has odd part `m` are constrained, and only to dip below
their own head `m`. -/
def S0104 : Prop :=
  ∀ C : ℕ, VerifiedUpTo C →
    (∀ m e j : ℕ, m % 2 = 1 → C < m →
      3 ^ (oddCount T (2 ^ e * m) j) < 2 ^ j → 2 ^ e * m ≤ T^[j] (2 ^ e * m) →
      ∃ i, i < j ∧ T^[i] (2 ^ e * m) % 2 = 1 ∧ T^[i] (2 ^ e * m) < m) →
    Goal

end Collatz.S
