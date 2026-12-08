import Collatz.S.S0107

theorem Collatz.P.S0107 : Collatz.S.S0107 := by
  intro h104 C hverified hdip
  apply h104 C hverified
  intro m e j hm hgt hcoeff hret
  have hpos : 0 < 2 ^ e * m := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨i, hij, hodd, hle⟩ := hdip (2 ^ e * m) j hpos hcoeff hret
  exact ⟨i, hij, hodd, by omega⟩
