import Collatz.S.S0068
import Collatz.P.S0039
import Collatz.Known.Sol.T003

namespace Collatz.P.S0068Aux

open Collatz

/-- Inserting initial halvings preserves a lower bound on the entire orbit. -/
theorem lower_bound_after_even_padding {m : ℕ} (hmin : ∀ k, m ≤ T^[k] m) (e i : ℕ) :
    m ≤ T^[i] (2 ^ e * m) := by
  rcases le_total e i with h | h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm e j, Function.iterate_add_apply,
      (Collatz.P.S0039Aux.iter_two_pow_mul m e).1]
    exact hmin j
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, mul_assoc, (Collatz.P.S0039Aux.iter_two_pow_mul (2 ^ j * m) i).1]
    exact Nat.le_mul_of_pos_left _ (by positivity)

open Collatz.P.S0039Aux in
/-- A seed that never drops gives a paradoxical segment starting at an even
padding of that seed, as in Rozier–Terracol Theorem 3.2. -/
theorem paradoxical_segment_of_no_drop {m : ℕ} (hm : 0 < m) (hmin : ∀ k, m ≤ T^[k] m) :
    ∃ e j : ℕ, 3 ^ oddCount T (2 ^ e * m) j < 2 ^ j ∧
      2 ^ e * m ≤ T^[j] (2 ^ e * m) := by
  classical
  by_cases h : ∃ k, 3 ^ oddCount T m k < 2 ^ k
  · obtain ⟨k, hk⟩ := h
    exact ⟨0, k, by simpa using hk, by simpa using hmin k⟩
  have hge (k : ℕ) : 2 ^ k ≤ 3 ^ oddCount T m k :=
    Nat.le_of_not_gt fun hk => h ⟨k, hk⟩
  have hmOdd : m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · have hhalf := Loop.two_T_even' he
      have hstay : m ≤ T m := by simpa using hmin 1
      omega
    · exact ho
  obtain ⟨a, b, ha, hgap, happrox⟩ := exists_approx_two_over_three (3 * m) (by omega)
  obtain ⟨k, hk⟩ := oddCount_surj_of_ge hge a
  have hkPos : 1 ≤ k := by
    by_contra! hzero
    have hk0 : k = 0 := by omega
    simp [hk0, oddCount] at hk
    omega
  have hkLt : k < b := by
    by_contra! hb
    have hp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hb
    have hge' := hge k
    rw [hk] at hge'
    omega
  let e := b - k
  have he : e + k = b := by dsimp [e]; omega
  have hpad := iter_two_pow_mul m e
  have hcount : oddCount T (2 ^ e * m) b = a := by
    rw [← he, oddCount_add, hpad.2, hpad.1, Nat.zero_add, hk]
  refine ⟨e, b, by rwa [hcount], ?_⟩
  rw [← he, Nat.add_comm e k, Function.iterate_add_apply, hpad.1]
  have hlow := odd_lower_bound hmOdd k hkPos
  rw [hk] at hlow
  have hmul : 3 * 2 ^ k * (2 ^ e * m) ≤ 3 * 2 ^ k * T^[k] m := calc
    _ = 3 * m * 2 ^ (e + k) := by rw [pow_add]; ring
    _ = 3 * m * 2 ^ b := by rw [he]
    _ ≤ (3 * m + 1) * 3 ^ a := happrox
    _ ≤ 3 * (2 ^ k * T^[k] m) := hlow
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

end Collatz.P.S0068Aux

open Collatz Collatz.P.S0068Aux in
theorem Collatz.P.S0068 : Collatz.S.S0068 := by
  intro C hver hDip n hn
  classical
  by_contra hNoReach
  have habove (i : ℕ) : C < T^[i] n := by
    by_contra! hi
    obtain ⟨j, hj⟩ := hver _ (Collatz.P.S0039Aux.iter_pos hn i) hi
    exact hNoReach ⟨j + i, by simpa only [Function.iterate_add_apply] using hj⟩
  have horbit : ∃ m : ℕ, ∃ i : ℕ, T^[i] n = m := ⟨n, 0, rfl⟩
  let m := Nat.find horbit
  obtain ⟨t, ht⟩ := Nat.find_spec horbit
  have hm : C < m := by
    change C < Nat.find horbit
    rw [← ht]
    exact habove t
  have hmin (k : ℕ) : m ≤ T^[k] m := by
    apply Nat.find_min' horbit
    exact ⟨k + t, by rw [Function.iterate_add_apply, ht]⟩
  obtain ⟨e, j, hgap, hend⟩ := paradoxical_segment_of_no_drop (by omega) hmin
  have hpos : 0 < 2 ^ e * m := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨i, _, _, hi⟩ := hDip _ _ hpos hgap hend
  have := lower_bound_after_even_padding hmin e i
  omega

