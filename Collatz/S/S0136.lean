import Collatz.Known.Tasks.T003
import Collatz.S.S0035
import Collatz.S.S0070
import Collatz.S.S0133

namespace Collatz.S

/-- Bridge: Paradoxical dip + Rhin + affine form give all-length rising spacing -/
def S0136 : Prop := Collatz.S.S0070 → Collatz.S.S0035 → Collatz.Loop.T003_statement → Collatz.S.S0133

end Collatz.S
