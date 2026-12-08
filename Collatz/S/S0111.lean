import Collatz.S.S0035
import Collatz.S.S0108
import Collatz.S.S0109

namespace Collatz.S

/-- Bridge: Telescoping lemma plus Rhin give the effective m-cycle bound -/
def S0111 : Prop := Collatz.S.S0108 → Collatz.S.S0035 → Collatz.S.S0109

end Collatz.S
