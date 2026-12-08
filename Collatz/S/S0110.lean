import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Simons–de Weger (2005): for each fixed `m` there are only finitely many m-cycles. Stated as:
for every `m` there is a bound `B` such that every `x ≥ 3` lying on a cycle of period `p > 0`
with exactly `m` local minima over that period (indices `i < p` with `T^i x` even and
`T^(i+1) x` odd, as in `S0020`) satisfies `x ≤ B`. Unconditional. -/
def S0110 : Prop :=
  ∀ m : ℕ, ∃ B : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card = m → x ≤ B

end Collatz.S
