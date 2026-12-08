import Collatz.Defs
import Collatz.D.CarryLessFamily

namespace Collatz.S

open Collatz.D.CarryLessFamily

/-- Deterministic parity bias in the divergent `CL7`-orbit of 71: from some time `K` on, at
least 11/20 of the first `k` orbit points are odd (`11·k ≤ 20·oddCount`). Equivalently the
bit length grows at least linearly (rate ≥ 1/10 per step). -/
def S0102 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 11 * k ≤ 20 * oddCount CL7 71 k

end Collatz.S
