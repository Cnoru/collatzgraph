import Collatz.S.S0007
import Collatz.S.S0035
import Collatz.S.S0114
import Collatz.S.S0115

namespace Collatz.S

/-- Bridge: Prefix telescoping + Rhin + odd-heavy prefixes give the run-count CST bound -/
def S0116 : Prop := Collatz.S.S0114 → Collatz.S.S0035 → Collatz.S.S0007 → Collatz.S.S0115

end Collatz.S
