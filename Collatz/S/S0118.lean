import Collatz.S.S0070
import Collatz.S.S0114
import Collatz.S.S0117

namespace Collatz.S

/-- Bridge: All-length dip plus prefix telescoping give the run-count bound for paradoxical segments -/
def S0118 : Prop := Collatz.S.S0070 → Collatz.S.S0114 → Collatz.S.S0117

end Collatz.S
