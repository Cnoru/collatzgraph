import Collatz.S.S0141

theorem Collatz.P.S0141 : Collatz.S.S0141 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro n k hn hlt
  by_contra h
  have hge : ∀ j, j ≤ k → n ≤ T^[j] n := fun j hj =>
    Nat.le_of_not_lt (fun hltj => h (Or.inl ⟨j, hj, hltj⟩))
  have hne : ∀ i j, i < j → j ≤ k → T^[i] n ≠ T^[j] n := fun i j hij hjk heq =>
    h (Or.inr ⟨i, j, hij, hjk, heq⟩)
  have hlin := hC n k (by omega) hne
  have hkn : n ≤ T^[k] n := hge k (Nat.le_refl k)
  have h1 : C * n * 3 ^ oddCount T n k < 2 ^ k * n := by
    rw [Nat.mul_right_comm]
    exact Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have h2 : 2 ^ k * n ≤ 2 ^ k * T^[k] n := Nat.mul_le_mul_left (2 ^ k) hkn
  omega
