import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Prefix telescoping lemma (the m-cycle telescoping inequality without any cycle):
for every `n` and every prefix length `k`, the number `a` of odd values among
`n, T n, …, T^[k-1] n` satisfies `2^a ≤ (n+1)^(2^(m+1))`, where `m` counts the indices
`i < k` with `T^[i] n` even and `T^[i+1] n` odd (so `m + 1` bounds the number of maximal odd
runs in the prefix). Equivalently `a ≤ 2^(m+1) · log₂(n+1)`. -/
def S0114 : Prop :=
  ∀ n k : ℕ,
    2 ^ (oddCount T n k) ≤
      (n + 1) ^ (2 ^ (((Finset.range k).filter
        (fun i => T^[i] n % 2 = 0 ∧ T^[i + 1] n % 2 = 1)).card + 1))

end Collatz.S
