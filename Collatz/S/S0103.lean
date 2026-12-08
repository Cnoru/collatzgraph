import Collatz.Defs
import Collatz.D.CarryLessGeneral

namespace Collatz.S

open Collatz.D.CarryLessGeneral

/-- Every carry-less Collatz world with an odd multiplier `m ≥ 5` (i.e. multiplier polynomial of
degree ≥ 2 over GF(2)) has an unbounded orbit: some starting point `n` whose `CLG m`-orbit
exceeds every bound. (Only `m = 3`, the degree-1 world of K005, is excluded.) -/
def S0103 : Prop :=
  ∀ m : ℕ, 5 ≤ m → m % 2 = 1 → ∃ n : ℕ, ∀ B : ℕ, ∃ k : ℕ, B < (CLG m)^[k] n

end Collatz.S
