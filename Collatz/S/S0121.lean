import Collatz.S.S0070
import Collatz.S.S0108
import Collatz.S.S0109

namespace Collatz.S

/-- Bridge: All-length dip plus the cycle telescoping lemma give the effective m-cycle bound -/
def S0121 : Prop := Collatz.S.S0070 → Collatz.S.S0108 → Collatz.S.S0109

end Collatz.S
