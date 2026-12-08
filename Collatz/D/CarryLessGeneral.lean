import Collatz.Defs

/-!
Carry-less Collatz maps with an arbitrary multiplier `m` (generalises
`Collatz.D.CarryLessFamily`). Bits of a natural number are read as a polynomial over GF(2).
`clMulG a b` is the carry-less (GF(2)[x]) product; the fuel `a` is at least the bit length of `a`.
`CLG m`: `n ↦ n/2` for even `n`, `n ↦ (clMulG m n xor 1)/2` for odd `n`.
For `m = 3, 5, 7` this is `Collatz.Loop.CL`, `CL5`, `CL7` respectively.
-/

namespace Collatz.D.CarryLessGeneral

/-- Fuel-bounded carry-less product: xor of `b·2^i` over the set bits `i` of `a`. -/
def clMulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b => (if a % 2 = 1 then b else 0) ^^^ clMulAux f (a / 2) (2 * b)

/-- Carry-less product of `a` and `b` (polynomial product over GF(2)). -/
def clMulG (a b : ℕ) : ℕ := clMulAux a a b

/-- Carry-less "m·n+1" shortcut map with multiplier `m`. -/
def CLG (m n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (clMulG m n ^^^ 1) / 2

end Collatz.D.CarryLessGeneral
