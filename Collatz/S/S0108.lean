import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Unconditional exponential lower bound for every element of a nontrivial cycle in terms of
its odd count `K` and its number `m` of local minima (over the period `p`):
`2^K ≤ (x + 1)^(2^m)`, i.e. `log₂(x+1) ≥ K / 2^m`. A local minimum is an index `i < p` with
`T^i x` even and `T^(i+1) x` odd (same count as in `S0020`). This is the telescoping inequality
of Hercher's proof (`log₂(n_r+1) ≥ (δ-1)·K/(δ^m-1)`, δ = log₂ 3), stated in integer form. -/
def S0108 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    2 ^ (oddCount T x p) ≤
      (x + 1) ^ (2 ^ ((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card)

end Collatz.S
