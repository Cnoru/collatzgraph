import Collatz.S.S0106

theorem Collatz.P.S0106 : Collatz.S.S0106 := by
  intro h69 m e j hm hgt hcoeff hret
  have hpos : 0 < 2 ^ e * m := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨i, hij, hodd, hle⟩ := h69 (2 ^ e * m) j hpos hcoeff hret
  exact ⟨i, hij, hodd, by omega⟩
