import Collatz.Defs

namespace Collatz.S

/-- Coefficient Stopping Time Conjecture up to a constant factor (unconditional form): there is
an absolute constant `C` such that for every `n ≥ 2` and every `k` with `C · 3^a < 2^k`
(`a` = number of odd values among `n, …, T^[k-1] n`), either the orbit drops below `n` at some
step `j ≤ k`, or it repeats a value within the first `k` steps
(`T^[i] n = T^[j] n` for some `i < j ≤ k`). -/
def S0139 : Prop :=
  ∃ C : ℕ, ∀ n k : ℕ, 2 ≤ n → C * 3 ^ (oddCount T n k) < 2 ^ k →
    (∃ j, j ≤ k ∧ T^[j] n < n) ∨ (∃ i j : ℕ, i < j ∧ j ≤ k ∧ T^[i] n = T^[j] n)

end Collatz.S
