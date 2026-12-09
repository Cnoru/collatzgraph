import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Cycle-doubling semiconjugacy in every carry-less Collatz world with odd multiplier `m`:
with `D(n) = (m + x) · n(x)^2` computed in GF(2)[x] (i.e. `clMulG (m ^^^ 2) (clMulG n n)`),
two steps of `CLG m` after `D` equal `D` after one step: `(CLG m)^[2] (D n) = D (CLG m n)`
for every natural `n`. -/
def S0125 : Prop :=
  ∀ m n : ℕ, m % 2 = 1 →
    (CLG m)^[2] (clMulG (m ^^^ 2) (clMulG n n)) =
      clMulG (m ^^^ 2) (clMulG (CLG m n) (CLG m n))

end Collatz.S
