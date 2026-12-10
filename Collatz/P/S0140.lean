import Collatz.S.S0140
import Collatz.Known.Sol1
import Collatz.Known.Sol.T003
import Collatz.Known.Sol.T004
import Collatz.Known.Sol.T006
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Collatz.P.S0140Aux

open Collatz BigOperators

private theorem correction_bound (x : ℕ) (k : ℕ) : Loop.corr x k + 2 ^ k ≤ 3 ^ k := by
  induction k with
  | zero => simp [Loop.corr]
  | succ k ih =>
      rw [pow_succ, pow_succ]
      simp only [Loop.corr]
      split <;> omega

private theorem low_odd_endpoint {x m : ℕ} (hx : x < 32 ^ m)
    (ha : oddCount T x (5 * m) ≤ 3 * m) : T^[5 * m] x < 2 * 27 ^ m := by
  have h₂ : (2 : ℕ) ^ (5 * m) = 32 ^ m := by rw [pow_mul]; norm_num
  have h₃ : (3 : ℕ) ^ (3 * m) = 27 ^ m := by rw [pow_mul]; norm_num
  have hmain := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) ha
  rw [h₃] at hmain
  have herr : Loop.corr x (5 * m) ≤ 32 ^ m * 27 ^ m := calc
    _ ≤ 3 ^ (5 * m) := by have := correction_bound x (5 * m); omega
    _ = 243 ^ m := by rw [pow_mul]; norm_num
    _ ≤ (32 * 27) ^ m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [mul_pow]
  have hscaled : 32 ^ m * T^[5 * m] x < 32 ^ m * (2 * 27 ^ m) := calc
    _ = 3 ^ oddCount T x (5 * m) * x + Loop.corr x (5 * m) := by
      rw [← h₂, Loop.T003_affine]
    _ ≤ 27 ^ m * x + Loop.corr x (5 * m) := by gcongr
    _ < 27 ^ m * 32 ^ m + 32 ^ m * 27 ^ m :=
      add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (by positivity)) herr
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hscaled

private theorem high_odd_count (s : Finset ℕ) (m : ℕ)
    (h : ∀ x ∈ s, x < 32 ^ m ∧ 3 * m < oddCount T x (5 * m)) :
    (s.card : ℝ) ≤ 30 ^ m := by
  have hsub : s ⊆ Finset.range (2 ^ (5 * m)) := by
    intro x hx
    rw [Finset.mem_range, pow_mul, show (2 : ℕ) ^ 5 = 32 by decide]
    exact (h x hx).1
  have hscaled : (s.card : ℝ) * (3 / 2) ^ (3 * m) ≤ 30 ^ m * (3 / 2) ^ (3 * m) := calc
    _ = ∑ x ∈ s, (3 / 2 : ℝ) ^ (3 * m) := by simp
    _ ≤ ∑ x ∈ s, (3 / 2 : ℝ) ^ oddCount T x (5 * m) := by
      exact Finset.sum_le_sum fun x hx => pow_le_pow_right₀ (by norm_num) (h x hx).2.le
    _ ≤ ∑ x ∈ Finset.range (2 ^ (5 * m)), (3 / 2 : ℝ) ^ oddCount T x (5 * m) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 + 3 / 2 : ℝ) ^ (5 * m) := Loop.weighted_sum _ _
    _ ≤ (30 * (3 / 2 : ℝ) ^ 3) ^ m := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow, pow_mul]
  exact le_of_mul_le_mul_right hscaled (by positivity)

private theorem five_mul_le_thirty_pow {m : ℕ} (hm : 1 ≤ m) : 5 * m ≤ 30 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · decide
    · have h1 := ih hpos
      rw [Nat.pow_succ]
      omega

private theorem visit_count {n k : ℕ}
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < k) {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ j ∈ s, T^[j] n < 32 ^ m) :
    (s.card : ℝ) ≤ 4 * 30 ^ m := by
  have hinj_le : ∀ i j, i ≤ k → j ≤ k → T^[i] n = T^[j] n → i = j := by
    intro i j hi hj hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact (hdist i j hlt hj hij).elim
    · exact heq
    · exact (hdist j i hgt hi hij.symm).elim
  let p := fun j : ℕ => oddCount T (T^[j] n) (5 * m) ≤ 3 * m
  let q := fun j : ℕ => j + 5 * m ≤ k
  let slo := (s.filter p).filter q
  let stail := (s.filter p).filter (fun j => ¬ q j)
  let shi := s.filter (fun j => ¬ p j)
  have hlo : slo.card ≤ 2 * 27 ^ m := by
    rw [← Finset.card_range (2 * 27 ^ m)]
    apply Finset.card_le_card_of_injOn (fun j => T^[j + 5 * m] n)
    · intro j hj
      have hj1 := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hj2 := Finset.mem_filter.mp hj1.1
      rw [Finset.mem_coe, Finset.mem_range]
      change T^[j + 5 * m] n < 2 * 27 ^ m
      rw [Nat.add_comm j, Function.iterate_add_apply]
      exact low_odd_endpoint (h j hj2.1) hj2.2
    · intro i hi j hj hij
      have hiq : i + 5 * m ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      have hjq : j + 5 * m ≤ k := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
      exact Nat.add_right_cancel (hinj_le (i + 5 * m) (j + 5 * m) hiq hjq hij)
  have htail : stail.card ≤ 5 * m := by
    rw [← Finset.card_range (5 * m)]
    apply Finset.card_le_card_of_injOn (fun j => k - 1 - j)
    · intro j hj
      have hj1 := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      have hjk : j < k := hs j (Finset.mem_filter.mp hj1.1).1
      have hnotq : ¬ (j + 5 * m ≤ k) := hj1.2
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp
      omega
    · intro i hi j hj hij
      have hik : i < k := hs i (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1).1
      have hjk : j < k := hs j (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1).1
      dsimp at hij
      omega
  have hhi : (shi.card : ℝ) ≤ 30 ^ m := by
    have hinj_shi : Set.InjOn (fun j => T^[j] n) shi := by
      intro i hi j hj hij
      have hik : i < k := hs i (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
      have hjk : j < k := hs j (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
      exact hinj_le i j (Nat.le_of_lt hik) (Nat.le_of_lt hjk) hij
    rw [← Finset.card_image_of_injOn hinj_shi]
    apply high_odd_count
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
    exact ⟨h j hjs, Nat.lt_of_not_ge hj'⟩
  have h1 : slo.card + stail.card = (s.filter p).card :=
    Finset.card_filter_add_card_filter_not (s := s.filter p) q
  have h2 : (s.filter p).card + shi.card = s.card :=
    Finset.card_filter_add_card_filter_not (s := s) p
  have hsplit : (slo.card : ℝ) + (stail.card : ℝ) + (shi.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast (by omega : slo.card + stail.card + shi.card = s.card)
  have hlo' : (slo.card : ℝ) ≤ 2 * 27 ^ m := by exact_mod_cast hlo
  have htail' : (stail.card : ℝ) ≤ 30 ^ m := by
    exact_mod_cast (htail.trans (five_mul_le_thirty_pow hm))
  have hpow : (27 : ℝ) ^ m ≤ 30 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  linarith

private theorem shells {n k m : ℕ}
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n)
    (floor_bound : ∀ t, t < k → 32 ^ m ≤ T^[t] n) (d : ℕ) (s : Finset ℕ)
    (hs : ∀ t ∈ s, t < k) (upper : ∀ t ∈ s, T^[t] n < 32 ^ (m + d)) :
    (∑ t ∈ s, (1 : ℝ) / (T^[t] n : ℕ)) ≤
      1920 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (m + d)) := by
  induction d generalizing s with
  | zero =>
    have empty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht =>
      (upper t ht).not_ge (floor_bound t (hs t ht))
    simp [empty]
  | succ d ih =>
    let q := m + d
    let p := fun j : ℕ => T^[j] n < 32 ^ q
    have low := ih (s.filter p) (fun j hj => hs j (Finset.mem_filter.mp hj).1)
      (fun j hj => (Finset.mem_filter.mp hj).2)
    have high : (∑ j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / (T^[j] n : ℕ)) ≤
        120 * (30 / 32 : ℝ) ^ q := calc
      _ ≤ ∑ _j ∈ s.filter (fun j => ¬ p j), (1 : ℝ) / 32 ^ q := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' : 32 ^ q ≤ T^[j] n := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj')
      _ = ((s.filter fun j => ¬ p j).card : ℝ) * (1 / 32 ^ q) := by simp
      _ ≤ (4 * 30 ^ (q + 1)) * (1 / 32 ^ q) := by
        gcongr
        apply visit_count hdist _ (fun j hj => hs j (Finset.mem_filter.mp hj).1) (by omega)
        exact fun j hj => upper j (Finset.mem_filter.mp hj).1
      _ = _ := by rw [pow_succ, div_pow]; ring
    rw [← Finset.sum_filter_add_sum_filter_not s p]
    change _ ≤ 1920 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ (q + 1))
    rw [pow_succ]
    change _ ≤ 1920 * ((30 / 32 : ℝ) ^ m - (30 / 32 : ℝ) ^ q) at low
    linarith

private theorem reciprocal_decay {n k m : ℕ}
    (hdist : ∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n)
    (floor_bound : ∀ t, t < k → 32 ^ m ≤ T^[t] n) :
    (∑ j ∈ Finset.range k, (1 : ℝ) / (T^[j] n : ℕ)) ≤ 1920 * (15 / 16 : ℝ) ^ m := by
  let s := Finset.range k
  let d := ∑ t ∈ s, T^[t] n
  have upper (t) (ht : t ∈ s) : T^[t] n < 32 ^ (m + d) := calc
    _ ≤ d := Finset.single_le_sum (f := fun j => T^[j] n) (fun _ _ => Nat.zero_le _) ht
    _ < 2 ^ d := Nat.lt_two_pow_self
    _ ≤ 32 ^ d := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h := shells hdist floor_bound d s (fun t ht => Finset.mem_range.mp ht) upper
  rw [show (30 / 32 : ℝ) = 15 / 16 by norm_num] at h
  linarith [show (0 : ℝ) ≤ (15 / 16 : ℝ) ^ (m + d) by positivity]

private noncomputable def coefficientLog (n k : ℕ) : ℝ :=
  (oddCount T n k : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2

private theorem orbit_log_bound {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log (T^[k] n : ℕ) ≤ Real.log n + coefficientLog n k +
      ∑ j ∈ Finset.range k, (1 : ℝ) / (T^[j] n : ℕ) := by
  induction k with
  | zero => simp [coefficientLog, oddCount]
  | succ k ih =>
      let x := T^[k] n
      have hx : 0 < (x : ℝ) := by exact_mod_cast iter_pos hn k
      rw [Finset.sum_range_succ, Function.iterate_succ_apply']
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have hstep : (T x : ℝ) = (x : ℝ) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := Loop.two_T_even' he
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T x : ℕ) ≤ _
        rw [hstep, Real.log_div hx.ne' (by norm_num)]
        have hcount : oddCount T n (k + 1) = oddCount T n k := by
          simp only [oddCount, ← show x = T^[k] n from rfl, he, Nat.add_zero]
        have hrec : coefficientLog n (k + 1) = coefficientLog n k - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        have hnonneg : 0 ≤ (1 : ℝ) / x := by positivity
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (_ + 1 / (x : ℝ))
        linarith
      · have hstep : (T x : ℝ) = (3 * (x : ℝ) + 1) / 2 := by
          apply (eq_div_iff (by norm_num)).2
          have h := Loop.two_T_odd' ho
          rw [Nat.mul_comm] at h
          exact_mod_cast h
        change Real.log (T x : ℕ) ≤ _
        rw [hstep, Real.log_div (by positivity) (by norm_num)]
        have hfactor : 3 * (x : ℝ) + 1 = 3 * (x : ℝ) * (1 + 1 / (3 * x)) := by
          field_simp
        have hlog : Real.log (1 + 1 / (3 * (x : ℝ))) ≤ 1 / (x : ℝ) := by
          have hh := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (x : ℝ)) by positivity)
          have hle : (1 : ℝ) / (3 * x) ≤ 1 / x := by
            apply one_div_le_one_div_of_le hx
            linarith
          linarith
        rw [hfactor, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) hx.ne']
        have hcount : oddCount T n (k + 1) = oddCount T n k + 1 := by
          simp only [oddCount, ← show x = T^[k] n from rfl, ho]
        have hrec : coefficientLog n (k + 1) = coefficientLog n k + Real.log 3 - Real.log 2 := by
          simp only [coefficientLog, hcount, Nat.cast_succ]; ring
        rw [hrec]
        change Real.log (x : ℝ) ≤ _ at ih
        change _ ≤ _ + (_ + 1 / (x : ℝ))
        linarith

end Collatz.P.S0140Aux

open Collatz Collatz.P.S0140Aux in
theorem Collatz.P.S0140 : Collatz.S.S0140 := by
  intro r hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hratio : (1 : ℝ) < ((r : ℝ) + 1) / r := by
    rw [one_lt_div hrR]
    linarith
  have hlogpos : 0 < Real.log (((r : ℝ) + 1) / r) := Real.log_pos hratio
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < Real.log (((r : ℝ) + 1) / r) / 1920 by positivity)
    (show (15 / 16 : ℝ) < 1 by norm_num)
  have hdecay : 1920 * (15 / 16 : ℝ) ^ m < Real.log (((r : ℝ) + 1) / r) := by linarith
  refine ⟨32 ^ m, fun n k hn hlt => ?_⟩
  by_contra h
  have hge : ∀ j, j ≤ k → n ≤ T^[j] n := fun j hj =>
    Nat.le_of_not_lt (fun hltj => h (Or.inl ⟨j, hj, hltj⟩))
  have hdist : ∀ i j, i < j → j ≤ k → T^[i] n ≠ T^[j] n := fun i j hij hjk heq =>
    h (Or.inr ⟨i, j, hij, hjk, heq⟩)
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by positivity) hn
  have floor_bound : ∀ t, t < k → 32 ^ m ≤ T^[t] n := fun t ht =>
    hn.trans (hge t (Nat.le_of_lt ht))
  have hrec := reciprocal_decay hdist floor_bound
  have horb := orbit_log_bound hnpos k
  dsimp [coefficientLog] at horb
  have hltR : ((r : ℝ) + 1) * (3 : ℝ) ^ oddCount T n k < (r : ℝ) * (2 : ℝ) ^ k := by
    exact_mod_cast hlt
  have hlog_lt := Real.log_lt_log (by positivity) hltR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hrR.ne' (by positivity),
    Real.log_pow, Real.log_pow] at hlog_lt
  have hlog_div : Real.log (((r : ℝ) + 1) / r) = Real.log ((r : ℝ) + 1) - Real.log r :=
    Real.log_div (by positivity) hrR.ne'
  have hlog_drop : Real.log (T^[k] n : ℕ) < Real.log (n : ℕ) := by linarith
  have hle_log : Real.log (n : ℕ) ≤ Real.log (T^[k] n : ℕ) :=
    Real.log_le_log (by exact_mod_cast hnpos) (by exact_mod_cast hge k (le_refl k))
  linarith
