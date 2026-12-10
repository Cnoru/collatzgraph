import Collatz.Defs
import Collatz.Goal
import Collatz.S.S0073
import Collatz.S.S0143

namespace Collatz.S

/-- Tight form of Rozier–Terracol Cor. 3.3. If every `1 ≤ n ≤ 1500000000` reaches 1,
CST holds along counterexample orbits (`S0073`), and the tight head dip `S0143` holds, then
every positive integer reaches 1. -/
def S0144 : Prop :=
  VerifiedUpTo 1500000000 → S0073 → S0143 → Goal

end Collatz.S
