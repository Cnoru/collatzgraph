import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Paradoxical segments with few odd runs are short (common generalization of the run-count
CST bound `S0115` and the effective m-cycle bound `S0109`): there is a constant `C` such that
whenever `n > 0`, `3^q < 2^j` (`q` = number of odd values among `n, …, T^[j-1] n`) and
`T^[j] n ≥ n`, then `j ≤ C^(m+1)`, where `m` counts the indices `i < j` with `T^[i] n` even and
`T^[i+1] n` odd. The segment may go below `n` in between. -/
def S0117 : Prop :=
  ∃ C : ℕ, ∀ n j : ℕ, 0 < n → 3 ^ (oddCount T n j) < 2 ^ j → n ≤ T^[j] n →
    j ≤ C ^ (((Finset.range j).filter
      (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1)

end Collatz.S
