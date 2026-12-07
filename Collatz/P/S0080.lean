import Collatz.S.S0080

namespace Collatz.P.S0080Aux

open Collatz

private theorem odd_lower_bound {m : ℕ} (hodd : m % 2 = 1) : ∀ k, 1 ≤ k →
    (3 * m + 1) * 3 ^ oddCount T m k ≤ 3 * (2 ^ k * T^[k] m) := by
  intro k hk
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction k' with
  | zero =>
    have hT : 2 * T m = 3 * m + 1 := by
      unfold T
      rw [if_neg (by omega)]
      omega
    have hodd1 : oddCount T m 1 = 1 := by simp [oddCount, hodd]
    simp only [Nat.zero_add, Function.iterate_one, pow_one, hodd1]
    rw [hT]
    omega
  | succ k' ih =>
    have hiter : T^[k' + 1 + 1] m = T (T^[k' + 1] m) :=
      Function.iterate_succ_apply' T (k' + 1) m
    set x := T^[k' + 1] m with hx_def
    rw [hiter]
    simp only [oddCount]
    rw [← hx_def]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, Nat.add_zero]
      have h2T : 2 * T x = x := by unfold T; rw [if_pos h]; omega
      calc (3 * m + 1) * 3 ^ oddCount T m (k' + 1)
          ≤ 3 * (2 ^ (k' + 1) * x) := ih
        _ = 3 * (2 ^ (k' + 1) * (2 * T x)) := by rw [h2T]
        _ = 3 * (2 ^ (k' + 1 + 1) * T x) := by ring
    · rw [h]
      have h2T : 2 * T x = 3 * x + 1 := by unfold T; rw [if_neg (by omega)]; omega
      calc (3 * m + 1) * 3 ^ (oddCount T m (k' + 1) + 1)
          = 3 * ((3 * m + 1) * 3 ^ oddCount T m (k' + 1)) := by ring
        _ ≤ 3 * (3 * (2 ^ (k' + 1) * x)) := Nat.mul_le_mul_left 3 ih
        _ ≤ 3 * (2 ^ (k' + 1) * (3 * x + 1)) := by
            have : 3 * (2 ^ (k' + 1) * x) ≤ 2 ^ (k' + 1) * (3 * x + 1) := by
              have hle : 3 * x ≤ 3 * x + 1 := by omega
              calc 3 * (2 ^ (k' + 1) * x) = 2 ^ (k' + 1) * (3 * x) := by ring
                _ ≤ 2 ^ (k' + 1) * (3 * x + 1) := Nat.mul_le_mul_left _ hle
            exact Nat.mul_le_mul_left 3 this
        _ = 3 * (2 ^ (k' + 1) * (2 * T x)) := by rw [h2T]
        _ = 3 * (2 ^ (k' + 1 + 1) * T x) := by ring

private theorem oddCount_surj_of_ge_le {m N a : ℕ}
    (hge : ∀ k, k ≤ N → 2 ^ k ≤ 3 ^ oddCount T m k)
    (haN : 2 * a + 1 ≤ N) :
    ∃ k, k ≤ 2 * a + 1 ∧ oddCount T m k = a := by
  have hstep : ∀ k t, t ≤ oddCount T m k → ∃ j, j ≤ k ∧ oddCount T m j = t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      simp [oddCount] at ht
      exact ⟨0, le_rfl, by simp [oddCount, ht]⟩
    | succ k ih =>
      intro t ht
      by_cases htle : t ≤ oddCount T m k
      · obtain ⟨j, hj, hjeq⟩ := ih t htle
        exact ⟨j, by omega, hjeq⟩
      · simp only [oddCount] at ht
        have hmod : T^[k] m % 2 ≤ 1 := by omega
        exact ⟨k + 1, le_rfl, by simp only [oddCount]; omega⟩
  have h3lt2 : 3 ^ a < 2 ^ (2 * a + 1) := by
    have h1 : 3 ^ a ≤ 4 ^ a := Nat.pow_le_pow_left (by decide) a
    have h2 : 4 ^ a = 2 ^ (2 * a) := by
      calc 4 ^ a = (2 ^ 2) ^ a := by norm_num
        _ = 2 ^ (2 * a) := (pow_mul 2 2 a).symm
    have h3 : 2 ^ (2 * a) < 2 ^ (2 * a + 1) :=
      Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hpow := hge (2 * a + 1) haN
  have halt : a ≤ oddCount T m (2 * a + 1) := by
    by_contra hgt
    have hlt : oddCount T m (2 * a + 1) < a := by omega
    have : 3 ^ oddCount T m (2 * a + 1) ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) hlt.le
    omega
  exact hstep (2 * a + 1) a halt

private theorem oddCount_add (n K : ℕ) : ∀ t,
    oddCount T n (K + t) = oddCount T n K + oddCount T (T^[K] n) t := by
  intro t
  induction t with
  | zero => simp [oddCount]
  | succ t ih =>
    rw [← Nat.add_assoc]
    simp only [oddCount]
    rw [ih, Nat.add_comm K t, Function.iterate_add_apply]
    omega

private theorem iter_two_pow_mul (m : ℕ) : ∀ e : ℕ,
    T^[e] (2 ^ e * m) = m ∧ oddCount T (2 ^ e * m) e = 0 := by
  intro e
  induction e with
  | zero => simp [oddCount]
  | succ e ih =>
    have hmul : 2 ^ (e + 1) * m = 2 * (2 ^ e * m) := by rw [pow_succ']; ring
    have hev : (2 ^ (e + 1) * m) % 2 = 0 := by rw [hmul]; omega
    have hT : T (2 ^ (e + 1) * m) = 2 ^ e * m := by
      unfold T
      rw [if_pos hev, hmul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    constructor
    · rw [Function.iterate_succ_apply, hT]
      exact ih.1
    · have hcomm : oddCount T (2 ^ (e + 1) * m) (e + 1) =
          oddCount T (2 ^ (e + 1) * m) (1 + e) := by rw [Nat.add_comm]
      rw [hcomm, oddCount_add, Function.iterate_one, hT, ih.2]
      simp [oddCount, hev]

private def bitLen (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else 1 + bitLen (n / 2)
termination_by n
decreasing_by omega

private theorem bitLen_spec (n : ℕ) (hn : 1 ≤ n) :
    2 ^ bitLen n ≤ n ∧ n < 2 ^ (bitLen n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · have : n = 1 := by omega
      subst this
      unfold bitLen
      simp
    · conv_lhs => unfold bitLen
      conv_rhs => unfold bitLen
      rw [if_neg hn1]
      have hhalf := ih (n / 2) (by omega) (by omega)
      have hp1 : 2 ^ (1 + bitLen (n / 2)) = 2 * 2 ^ bitLen (n / 2) := by
        rw [Nat.add_comm, pow_succ]; ring
      have hp2 : 2 ^ (1 + bitLen (n / 2) + 1) = 2 * 2 ^ (bitLen (n / 2) + 1) := by
        have : 1 + bitLen (n / 2) + 1 = (bitLen (n / 2) + 1) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hp1, hp2]
      omega

private theorem three_pow_ne_two_pow {a b : ℕ} (ha : 1 ≤ a) : 3 ^ a ≠ 2 ^ b := by
  intro h
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : 3 ≤ 3 ^ a := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
    omega
  · have ho : Odd (3 ^ a) := Odd.pow (by decide)
    have he : Even (2 ^ b) := Nat.even_pow.mpr ⟨even_two, hb.ne'⟩
    rw [h] at ho
    exact (Nat.not_even_iff_odd.mpr ho) he

private theorem bern_nat (x : ℕ) : ∀ s, (x + s) * x ^ s ≤ x * (x + 1) ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have hle : x ^ s ≤ (x + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    calc (x + (s + 1)) * x ^ (s + 1)
        = x * ((x + s) * x ^ s) + x * x ^ s := by ring
      _ ≤ x * (x * (x + 1) ^ s) + x * (x + 1) ^ s := by gcongr
      _ = x * (x + 1) ^ (s + 1) := by ring

private theorem exists_approx_two_over_three_quant
    (h35 : Collatz.S.S0035) (M : ℕ) (hM : 3 ≤ M) :
    ∃ a b : ℕ, 1 ≤ a ∧ 3 ^ a < 2 ^ b ∧ M * 2 ^ b ≤ (M + 1) * 3 ^ a ∧
      b ≤ (2 * M) ^ 15 + 1 ∧ 2 * a + 1 ≤ 2 * (2 * M) ^ 15 + 1 := by
  have hM_pos : 0 < M := by omega
  let f : ℕ → ℕ := fun i => bitLen (3 ^ i)
  let bucket : ℕ → ℕ := fun i => (M * (3 ^ i - 2 ^ f i)) / 2 ^ f i
  have hf : ∀ i, 2 ^ f i ≤ 3 ^ i ∧ 3 ^ i < 2 ^ (f i + 1) :=
    fun i => bitLen_spec (3 ^ i) (Nat.one_le_pow i 3 (by decide))
  have hmaps : ∀ i ∈ Finset.range (M + 1), bucket i ∈ Finset.range M := by
    intro i _
    rw [Finset.mem_range]
    have hfi := hf i
    have hlt : M * (3 ^ i - 2 ^ f i) < M * 2 ^ f i := by
      have : 3 ^ i - 2 ^ f i < 2 ^ f i := by
        have : 2 ^ (f i + 1) = 2 * 2 ^ f i := by rw [pow_succ]; ring
        omega
      exact Nat.mul_lt_mul_of_pos_left this hM_pos
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (2 ^ f i) M]; exact hlt)
  have hcard : (Finset.range M).card < (Finset.range (M + 1)).card := by simp
  obtain ⟨i1, hi1, i2, hi2, hne, heq_b⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi1 hi2
  have hij : ∃ i j, i < j ∧ j ≤ M ∧ bucket i = bucket j := by
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨i1, i2, h, by omega, heq_b⟩
    · exact ⟨i2, i1, h, by omega, heq_b.symm⟩
  obtain ⟨i, j, hlt_ij, hj_le_M, hbeq⟩ := hij
  set t := bucket i
  have hbounds : ∀ u, bucket u = t →
      (M + t) * 2 ^ f u ≤ M * 3 ^ u ∧ M * 3 ^ u < (M + t + 1) * 2 ^ f u := by
    intro u hu
    have hfu := hf u
    have hpos : 0 < 2 ^ f u := Nat.pow_pos (by decide : 0 < 2)
    have hdiv_le : t * 2 ^ f u ≤ M * (3 ^ u - 2 ^ f u) := by
      rw [← hu]
      exact Nat.div_mul_le_self _ _
    have hdiv_lt : M * (3 ^ u - 2 ^ f u) < (t + 1) * 2 ^ f u := by
      have hdm := Nat.div_add_mod (M * (3 ^ u - 2 ^ f u)) (2 ^ f u)
      have hmod := Nat.mod_lt (M * (3 ^ u - 2 ^ f u)) hpos
      have hqu : M * (3 ^ u - 2 ^ f u) / 2 ^ f u = t := hu
      rw [hqu] at hdm
      nlinarith
    have hsub : M * (3 ^ u - 2 ^ f u) + M * 2 ^ f u = M * 3 ^ u := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hfu.1]
    constructor <;> nlinarith
  have hi_b := hbounds i rfl
  have hj_b := hbounds j hbeq.symm
  have hfi_le_fj : f i ≤ f j := by
    have h3lt : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by decide) hlt_ij
    have h1 := (hf i).1
    have h2 := (hf j).2
    have hpowlt : 2 ^ f i < 2 ^ (f j + 1) := by omega
    by_contra hgt
    have hle : f j + 1 ≤ f i := by omega
    have : 2 ^ (f j + 1) ≤ 2 ^ f i := Nat.pow_le_pow_right (by decide) hle
    omega
  set a0 := j - i
  set b0 := f j - f i
  have ha0 : 1 ≤ a0 := by omega
  have ha0_le_M : a0 ≤ M := by omega
  have hj_eq : j = i + a0 := by omega
  have hfj_eq : f j = f i + b0 := by omega
  have hne_pow := three_pow_ne_two_pow (a := a0) (b := b0) ha0
  have h3_le_22 : 3 ^ a0 ≤ 2 ^ (2 * a0) := by
    calc 3 ^ a0 ≤ 4 ^ a0 := Nat.pow_le_pow_left (by decide) a0
      _ = (2 ^ 2) ^ a0 := by norm_num
      _ = 2 ^ (2 * a0) := (pow_mul 2 2 a0).symm
  rcases Nat.lt_or_gt_of_ne hne_pow with h3lt2 | h2lt3
  · have hmul : (M + t) * 2 ^ f j * (M * 3 ^ i) < M * 3 ^ j * ((M + t + 1) * 2 ^ f i) :=
      Nat.mul_lt_mul_of_le_of_lt hj_b.1 hi_b.2 (by positivity)
    rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
    have hcancel : (M + t) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) <
        (M + t + 1) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) := by
      linarith
    have hred : (M + t) * 2 ^ b0 < (M + t + 1) * 3 ^ a0 :=
      Nat.lt_of_mul_lt_mul_right hcancel
    have happrox : M * 2 ^ b0 ≤ (M + 1) * 3 ^ a0 := by nlinarith
    have hb0_le_2a0 : b0 ≤ 2 * a0 := by
      have hlt_pow : M * 2 ^ b0 < M * 2 ^ (2 * a0 + 1) := by
        calc M * 2 ^ b0
            ≤ (M + 1) * 3 ^ a0 := happrox
          _ < (2 * M) * 3 ^ a0 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
          _ ≤ (2 * M) * 2 ^ (2 * a0) := Nat.mul_le_mul_left _ h3_le_22
          _ = M * 2 ^ (2 * a0 + 1) := by rw [pow_succ']; ring
      have h2lt : 2 ^ b0 < 2 ^ (2 * a0 + 1) := Nat.lt_of_mul_lt_mul_left hlt_pow
      by_contra hgt
      have : 2 ^ (2 * a0 + 1) ≤ 2 ^ b0 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2M_le_pow : 2 * M ≤ (2 * M) ^ 15 := by
      calc 2 * M = (2 * M) ^ 1 := (pow_one _).symm
        _ ≤ (2 * M) ^ 15 := Nat.pow_le_pow_right (by omega) (by decide)
    exact ⟨a0, b0, ha0, h3lt2, happrox, by omega, by omega⟩
  · have hmul : (M + t) * 2 ^ f i * (M * 3 ^ j) < M * 3 ^ i * ((M + t + 1) * 2 ^ f j) :=
      Nat.mul_lt_mul_of_le_of_lt hi_b.1 hj_b.2 (by positivity)
    rw [hfj_eq, hj_eq, pow_add, pow_add] at hmul
    have hcancel : (M + t) * 3 ^ a0 * (M * 3 ^ i * 2 ^ f i) <
        (M + t + 1) * 2 ^ b0 * (M * 3 ^ i * 2 ^ f i) := by
      linarith
    have hred : (M + t) * 3 ^ a0 < (M + t + 1) * 2 ^ b0 :=
      Nat.lt_of_mul_lt_mul_right hcancel
    have hM3 : M * 3 ^ a0 < (M + 1) * 2 ^ b0 := by nlinarith
    have hb0_le_2M : b0 ≤ 2 * M := by
      have hlt2 : 2 ^ b0 < 2 ^ (2 * a0) := lt_of_lt_of_le h2lt3 h3_le_22
      have hb0_lt : b0 < 2 * a0 := by
        by_contra hge
        have : 2 ^ (2 * a0) ≤ 2 ^ b0 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      omega
    have ha0_le_b0 : a0 ≤ b0 := by
      have h2a0_lt_3a0 : 2 ^ a0 < 3 ^ a0 := Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
      have h3_lt_2b1 : 3 ^ a0 < 2 ^ (b0 + 1) := by
        have hlt_m : M * 3 ^ a0 < M * 2 ^ (b0 + 1) := by
          calc M * 3 ^ a0
              < (M + 1) * 2 ^ b0 := hM3
            _ ≤ (2 * M) * 2 ^ b0 := Nat.mul_le_mul_right _ (by omega)
            _ = M * 2 ^ (b0 + 1) := by rw [pow_succ']; ring
        exact Nat.lt_of_mul_lt_mul_left hlt_m
      have h2a0_lt : 2 ^ a0 < 2 ^ (b0 + 1) := h2a0_lt_3a0.trans h3_lt_2b1
      by_contra hgt
      have : 2 ^ (b0 + 1) ≤ 2 ^ a0 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hb0_ge2 : 2 ≤ b0 := by
      by_contra hb0_lt
      have h2b0_le2 : 2 ^ b0 ≤ 2 := by
        calc 2 ^ b0 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 2 := pow_one 2
      have h3a0_ge3 : 3 ≤ 3 ^ a0 := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ a0 := Nat.pow_le_pow_right (by decide) ha0
      have h3M : 3 * M ≤ M * 3 ^ a0 := by
        rw [Nat.mul_comm M (3 ^ a0)]
        exact Nat.mul_le_mul_right M h3a0_ge3
      have hM2 : (M + 1) * 2 ^ b0 ≤ (M + 1) * 2 := Nat.mul_le_mul_left (M + 1) h2b0_le2
      omega
    have hex : ∃ s, 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := by
      set x := 2 ^ b0
      have hx : 1 ≤ x := Nat.one_le_pow b0 2 (by decide)
      refine ⟨x + 1, ?_⟩
      have hbern := bern_nat x (x + 1)
      have hpow_le : (x + 1) ^ (x + 1) ≤ (3 ^ a0) ^ (x + 1) :=
        Nat.pow_le_pow_left (by omega) (x + 1)
      have hstrict : x * (2 * x ^ (x + 1)) < x * (3 ^ a0) ^ (x + 1) := by
        calc x * (2 * x ^ (x + 1))
            = (2 * x) * x ^ (x + 1) := by ring
          _ < (x + (x + 1)) * x ^ (x + 1) :=
              Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
          _ ≤ x * (x + 1) ^ (x + 1) := hbern
          _ ≤ x * (3 ^ a0) ^ (x + 1) := Nat.mul_le_mul_left x hpow_le
      exact Nat.lt_of_mul_lt_mul_left hstrict
    classical
    set s := Nat.find hex
    have hs_spec : 2 * (2 ^ b0) ^ s < (3 ^ a0) ^ s := Nat.find_spec hex
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0] at hs_spec
      simp at hs_spec
    have hs1 : s ≠ 1 := by
      intro h1
      rw [h1] at hs_spec
      simp only [pow_one] at hs_spec
      have hm1 : M * (2 * 2 ^ b0) < M * 3 ^ a0 := Nat.mul_lt_mul_of_pos_left hs_spec hM_pos
      have hm2 : (M + 1) * 2 ^ b0 ≤ (2 * M) * 2 ^ b0 :=
        Nat.mul_le_mul_right (2 ^ b0) (by omega)
      have hm3 : M * (2 * 2 ^ b0) = (2 * M) * 2 ^ b0 := by ring
      omega
    set r := s - 1
    have hr : 1 ≤ r := by omega
    have hs_eq : s = r + 1 := by omega
    have hr_le : (3 ^ a0) ^ r ≤ 2 * (2 ^ b0) ^ r := by
      have hmin := Nat.find_min hex (show r < s by omega)
      omega
    -- Use Rhin's bound (`h35`) on `(0, -b0, a0)` to prove `r ≤ b0 ^ 14`.
    have hr_le_pow : r ≤ b0 ^ 14 := by
      let δ : ℝ := (a0 : ℝ) * Real.log 3 - (b0 : ℝ) * Real.log 2
      have hδ_pos : 0 < δ := by
        have h23_R : (2 : ℝ) ^ b0 < (3 : ℝ) ^ a0 := by exact_mod_cast h2lt3
        have hlog := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) b0) h23_R
        rw [Real.log_pow, Real.log_pow] at hlog
        dsimp only [δ]
        linarith
      have hmax : max |-(b0 : ℤ)| |(a0 : ℤ)| = (b0 : ℤ) := by
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg b0), abs_of_nonneg (Nat.cast_nonneg a0)]
        exact max_eq_left (by exact_mod_cast ha0_le_b0)
      have hrhin := h35 0 (-(b0 : ℤ)) (a0 : ℤ) (by rw [hmax]; exact_mod_cast hb0_ge2)
      rw [hmax] at hrhin
      have heq : ((0 : ℤ) : ℝ) + ((-(b0 : ℤ) : ℤ) : ℝ) * Real.log 2 +
          ((a0 : ℤ) : ℝ) * Real.log 3 = δ := by
        push_cast
        dsimp only [δ]
        ring
      rw [heq, abs_of_pos hδ_pos] at hrhin
      have hrhin' : (b0 : ℝ) ^ (-(133 / 10 : ℝ)) ≤ δ := by
        simpa only [Int.cast_natCast] using hrhin
      have hrδ_le : (r : ℝ) * δ ≤ 1 := by
        have hr_R : ((3 : ℝ) ^ a0) ^ r ≤ 2 * ((2 : ℝ) ^ b0) ^ r := by exact_mod_cast hr_le
        have h3_pos : (0 : ℝ) < ((3 : ℝ) ^ a0) ^ r :=
          pow_pos (pow_pos (by norm_num : (0 : ℝ) < 3) a0) r
        have h2_pos : (0 : ℝ) < ((2 : ℝ) ^ b0) ^ r :=
          pow_pos (pow_pos (by norm_num : (0 : ℝ) < 2) b0) r
        have hlog := Real.log_le_log h3_pos hr_R
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h2_pos.ne',
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        have hl2_le1 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        dsimp only [δ]
        have hsub : (r : ℝ) * ((a0 : ℝ) * Real.log 3 - (b0 : ℝ) * Real.log 2) =
            (r : ℝ) * ((a0 : ℝ) * Real.log 3) - (r : ℝ) * ((b0 : ℝ) * Real.log 2) := by ring
        linarith
      have hb0_pos : (0 : ℝ) < (b0 : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb0_ge1 : (1 : ℝ) ≤ (b0 : ℝ) := by exact_mod_cast (show 1 ≤ b0 by omega)
      have hr_mul : (r : ℝ) * (b0 : ℝ) ^ (-(133 / 10 : ℝ)) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hrhin' (Nat.cast_nonneg r)).trans hrδ_le
      rw [Real.rpow_neg hb0_pos.le, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos hb0_pos _)] at hr_mul
      have hr_le_rpow14 : (r : ℝ) ≤ (b0 : ℝ) ^ (14 : ℕ) := by
        calc (r : ℝ)
            ≤ (b0 : ℝ) ^ (133 / 10 : ℝ) := hr_mul
          _ ≤ (b0 : ℝ) ^ (14 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hb0_ge1 (by norm_num)
          _ = (b0 : ℝ) ^ (14 : ℕ) := Real.rpow_natCast (b0 : ℝ) 14
      exact_mod_cast hr_le_rpow14
    have hb0r_le : b0 * r ≤ (2 * M) ^ 15 := by
      calc b0 * r
          ≤ b0 * b0 ^ 14 := Nat.mul_le_mul_left b0 hr_le_pow
        _ = b0 ^ 15 := (pow_succ' b0 14).symm
        _ ≤ (2 * M) ^ 15 := Nat.pow_le_pow_left hb0_le_2M 15
    have ha0r_le : a0 * r ≤ (2 * M) ^ 15 :=
      (Nat.mul_le_mul_right r ha0_le_b0).trans hb0r_le
    refine ⟨a0 * r, b0 * r + 1, Nat.mul_pos ha0 hr, ?_, ?_, by omega, by omega⟩
    · have hne2 := three_pow_ne_two_pow (a := a0 * r) (b := b0 * r + 1) (Nat.mul_pos ha0 hr)
      have hle2 : 3 ^ (a0 * r) ≤ 2 ^ (b0 * r + 1) := by
        rw [pow_mul, pow_succ, pow_mul, mul_comm]
        exact hr_le
      omega
    · rw [hs_eq] at hs_spec
      have h1 : M * (2 ^ (b0 * r + 1) * 2 ^ b0) = M * (2 * (2 ^ b0) ^ (r + 1)) := by
        rw [pow_succ (2 ^ b0) r, pow_succ 2 (b0 * r), pow_mul]
        ring
      have h2 : (3 ^ a0) ^ (r + 1) = 3 ^ (a0 * r) * 3 ^ a0 := by
        rw [pow_succ, pow_mul]
      have hlt_all : M * 2 ^ (b0 * r + 1) * 2 ^ b0 < (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by
        calc M * 2 ^ (b0 * r + 1) * 2 ^ b0
            = M * (2 * (2 ^ b0) ^ (r + 1)) := by rw [mul_assoc, h1]
          _ < M * (3 ^ a0) ^ (r + 1) := Nat.mul_lt_mul_of_pos_left hs_spec hM_pos
          _ = 3 ^ (a0 * r) * (M * 3 ^ a0) := by rw [h2]; ring
          _ < 3 ^ (a0 * r) * ((M + 1) * 2 ^ b0) := Nat.mul_lt_mul_of_pos_left hM3 (by positivity)
          _ = (M + 1) * 3 ^ (a0 * r) * 2 ^ b0 := by ring
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt_all)

end Collatz.P.S0080Aux

open Collatz Collatz.P.S0080Aux in
theorem Collatz.P.S0080 : Collatz.S.S0080 := by
  intro h35 m hm hm_min
  have hm_odd : m % 2 = 1 := by
    by_contra hnot
    have hev : m % 2 = 0 := by omega
    have h1 := hm_min 1
    simp only [Function.iterate_one] at h1
    unfold T at h1
    rw [if_pos hev] at h1
    omega
  by_cases hex : ∃ k, k ≤ (4 * m) ^ 20 ∧ 3 ^ oddCount T m k < 2 ^ k
  · obtain ⟨k, hk_le, hk32⟩ := hex
    refine ⟨0, k, hk_le, ?_, ?_⟩
    · simpa using hk32
    · simpa using hm_min k
  · push Not at hex
    have hbound_m : 2 * (6 * m) ^ 15 + 1 ≤ (4 * m) ^ 20 := by
      have hconst : 2 * 6 ^ 15 + 1 ≤ 4 ^ 20 := by decide
      have hm15 : 1 ≤ m ^ 15 := Nat.one_le_pow 15 m hm
      have hm15_le_20 : m ^ 15 ≤ m ^ 20 := Nat.pow_le_pow_right hm (by decide)
      calc 2 * (6 * m) ^ 15 + 1
          = 2 * 6 ^ 15 * m ^ 15 + 1 := by rw [mul_pow, ← mul_assoc]
        _ ≤ 2 * 6 ^ 15 * m ^ 15 + m ^ 15 := Nat.add_le_add_left hm15 _
        _ = (2 * 6 ^ 15 + 1) * m ^ 15 := by rw [add_mul, one_mul]
        _ ≤ 4 ^ 20 * m ^ 15 := Nat.mul_le_mul_right _ hconst
        _ ≤ 4 ^ 20 * m ^ 20 := Nat.mul_le_mul_left _ hm15_le_20
        _ = (4 * m) ^ 20 := (mul_pow 4 m 20).symm
    obtain ⟨a, b, ha, h3lt2, happrox, hb_le, ha_le⟩ :=
      exists_approx_two_over_three_quant h35 (3 * m) (by omega)
    have h23 : 2 * (3 * m) = 6 * m := by ring
    rw [h23] at hb_le ha_le
    have ha_N : 2 * a + 1 ≤ (4 * m) ^ 20 := ha_le.trans hbound_m
    have hb_N : b ≤ (4 * m) ^ 20 := by
      have h1 : (6 * m) ^ 15 + 1 ≤ 2 * (6 * m) ^ 15 + 1 := by omega
      exact hb_le.trans (h1.trans hbound_m)
    obtain ⟨k, hk_le, hk_eq⟩ := oddCount_surj_of_ge_le hex ha_N
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      rw [hk_eq0] at hk_eq
      simp [oddCount] at hk_eq
      omega
    have hkb : k < b := by
      have h2k : 2 ^ k ≤ 3 ^ a := hk_eq ▸ hex k (hk_le.trans ha_N)
      have h2lt : 2 ^ k < 2 ^ b := lt_of_le_of_lt h2k h3lt2
      by_contra hge
      have : 2 ^ b ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    set e := b - k
    have heb : e + k = b := by omega
    set n := 2 ^ e * m
    have h2e := iter_two_pow_mul m e
    have hTn : T^[b] n = T^[k] m := by
      rw [← heb, Nat.add_comm e k, Function.iterate_add_apply, h2e.1]
    have hodd_n : oddCount T n b = a := by
      rw [← heb, oddCount_add, h2e.2, h2e.1, Nat.zero_add, hk_eq]
    have hn_le_T : n ≤ T^[b] n := by
      rw [hTn]
      have hlow := odd_lower_bound hm_odd k hk_pos
      rw [hk_eq] at hlow
      have hmul : 3 * 2 ^ k * n ≤ 3 * 2 ^ k * T^[k] m := by
        calc 3 * 2 ^ k * n
            = 3 * m * 2 ^ (e + k) := by dsimp only [n]; rw [pow_add]; ring
          _ = 3 * m * 2 ^ b := by rw [heb]
          _ ≤ (3 * m + 1) * 3 ^ a := happrox
          _ ≤ 3 * (2 ^ k * T^[k] m) := hlow
          _ = 3 * 2 ^ k * T^[k] m := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    exact ⟨e, b, hb_N, by rw [hodd_n]; exact h3lt2, hn_le_T⟩
