import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less analogue of the telescoping lemma `S0108`: every element `x ≥ 3` of a `CL5`-cycle
of period `p > 0` satisfies `2^K ≤ (x + 1)^(2^m)`, where `K = oddCount CL5 x p` is the number of
odd values over one period and `m` is the number of local minima over that period (indices
`i < p` with `CL5^[i] x` even and `CL5^[i+1] x` odd), exactly as in `S0108`. -/
def S0129 : Prop :=
  ∀ x p : ℕ, 3 ≤ x → 0 < p → CL5^[p] x = x →
    2 ^ (oddCount CL5 x p) ≤
      (x + 1) ^ (2 ^ ((Finset.range p).filter
        (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card)

end Collatz.S
