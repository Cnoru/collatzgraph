import Collatz.Defs
import Collatz.D.CarryLessFamily
import Mathlib.Data.Finset.Card

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Carry-less "5n+1" (`CL5`) has infinitely many 1-cycles: above every bound `B` there is a
periodic point `x > B` (`CL5^[p] x = x`, `p > 0`) whose cycle has exactly one local minimum per
period, counted as in `S0020`/`S0122`: exactly one index `i < p` with `CL5^[i] x` even and
`CL5^[i+1] x` odd. (Carry-less failure of both Steiner's theorem `S0122` and the
Simons–de Weger finiteness `S0110` at `m = 1`.) -/
def S0128 : Prop :=
  ∀ B : ℕ, ∃ x p : ℕ, B < x ∧ 0 < p ∧ CL5^[p] x = x ∧
    ((Finset.range p).filter
      (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card = 1

end Collatz.S
