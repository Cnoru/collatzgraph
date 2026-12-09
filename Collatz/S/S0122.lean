import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Unconditional Steiner theorem (no nontrivial 1-cycles): every nontrivial cycle of `T`
(`x ≥ 3`, `T^p x = x`, `p > 0`) has at least 2 local minima per period, where local minima are
counted as in `S0020`: indices `i < p` with `T^i x` even and `T^(i+1) x` odd. No verification
hypothesis is assumed. -/
def S0122 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    2 ≤ ((Finset.range p).filter
      (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

end Collatz.S
