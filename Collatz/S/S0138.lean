import Collatz.Defs

namespace Collatz.S

/-- Uniform linearization of every orbit before it cycles: there is an absolute constant `C`
(independent of `n`) such that for every `n > 0` and every `k`, if the values
`n, T n, …, T^[k] n` are pairwise distinct, then `2^k · T^[k] n ≤ C · n · 3^a`, where
`a = oddCount T n k` is the number of odd values among `n, …, T^[k-1] n`.
(Together with the trivial `n · 3^a ≤ 2^k · T^[k] n`, the orbit stays within the factor `C` of its
linear model `n · 3^a / 2^k` until the first repetition.) -/
def S0138 : Prop :=
  ∃ C : ℕ, ∀ n k : ℕ, 0 < n →
    (∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n) →
      2 ^ k * T^[k] n ≤ C * n * 3 ^ (oddCount T n k)

end Collatz.S
