import Collatz.Defs
import Mathlib.Data.Finset.Card

namespace Collatz.S

/-- Effective bound for m-cycles: there is a constant `C` such that every nontrivial cycle
(`x ≥ 3`, `T^p x = x`, `p > 0`) has at most `C^m` odd steps over the period `p`, where `m` is
the number of local minima over that period (indices `i < p` with `T^i x` even and
`T^(i+1) x` odd, as in `S0020`). Unconditional: no verification bound is assumed. -/
def S0109 : Prop :=
  ∃ C : ℕ, ∀ x p : ℕ, 3 ≤ x → 0 < p → T^[p] x = x →
    oddCount T x p ≤
      C ^ ((Finset.range p).filter
        (fun i => T^[i] x % 2 = 0 ∧ T^[i + 1] x % 2 = 1)).card

end Collatz.S
