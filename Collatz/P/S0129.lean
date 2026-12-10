import Collatz.S.S0129
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Collatz.P.S0129Aux

open Collatz.D.CarryLessFamily Finset

/-! ### Part 1: Elementary bitwise and `z5` identities -/

private def z5 (n : ℕ) : ℕ := n ^^^ (2 * n) ^^^ (4 * n) ^^^ 1

private theorem testBit_two_mul_zero (n : ℕ) : (2 * n).testBit 0 = false := by
  rw [Nat.testBit_zero]
  have h : (2 * n) % 2 = 0 := by omega
  simp [h]

private theorem testBit_two_mul_succ (n i : ℕ) : (2 * n).testBit (i + 1) = n.testBit i := by
  rw [← Nat.testBit_div_two]
  have h : 2 * n / 2 = n := by omega
  rw [h]

private theorem testBit_four_mul_zero (n : ℕ) : (4 * n).testBit 0 = false := by
  rw [show 4 * n = 2 * (2 * n) by ring, testBit_two_mul_zero]

private theorem testBit_four_mul_one (n : ℕ) : (4 * n).testBit 1 = false := by
  rw [show 4 * n = 2 * (2 * n) by ring, testBit_two_mul_succ, testBit_two_mul_zero]

private theorem testBit_four_mul_add_two (n i : ℕ) : (4 * n).testBit (i + 2) = n.testBit i := by
  rw [show 4 * n = 2 * (2 * n) by ring, testBit_two_mul_succ, testBit_two_mul_succ]

private theorem testBit_one_zero : (1 : ℕ).testBit 0 = true := by decide

private theorem testBit_one_succ (i : ℕ) : (1 : ℕ).testBit (i + 1) = false := by
  rw [← Nat.testBit_div_two]
  simp

private theorem two_mul_xor (a b : ℕ) : 2 * (a ^^^ b) = (2 * a) ^^^ (2 * b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_xor, testBit_two_mul_zero, testBit_two_mul_zero, testBit_two_mul_zero]
    rfl
  | succ i =>
    rw [Nat.testBit_xor, testBit_two_mul_succ, testBit_two_mul_succ, testBit_two_mul_succ,
      Nat.testBit_xor]

private theorem four_mul_xor (a b : ℕ) : 4 * (a ^^^ b) = (4 * a) ^^^ (4 * b) := by
  rw [show 4 * (a ^^^ b) = 2 * (2 * (a ^^^ b)) by ring, two_mul_xor, two_mul_xor]
  congr 1 <;> ring

private theorem CL5_even {n : ℕ} (h : n % 2 = 0) : CL5 n = n / 2 := by
  simp [CL5, h]

private theorem CL5_odd {n : ℕ} (h : n % 2 = 1) : CL5 n = (n ^^^ (4 * n) ^^^ 1) / 2 := by
  simp [CL5, h]

private theorem two_mul_CL5_odd {n : ℕ} (h : n % 2 = 1) : 2 * CL5 n = n ^^^ (4 * n) ^^^ 1 := by
  rw [CL5_odd h]
  have hbit : (n ^^^ (4 * n) ^^^ 1).testBit 0 = false := by
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_zero, testBit_four_mul_zero, testBit_one_zero]
    simp [h]
  have heven : (n ^^^ (4 * n) ^^^ 1) % 2 = 0 := by
    rw [Nat.testBit_zero] at hbit
    rcases Nat.mod_two_eq_zero_or_one (n ^^^ (4 * n) ^^^ 1) with h0 | h1
    · exact h0
    · simp [h1] at hbit
  omega

private theorem two_mul_z5_CL5 {n : ℕ} (h : n % 2 = 1) :
    2 * z5 (CL5 n) = z5 n ^^^ (4 * z5 n) := by
  have h1 : 2 * z5 (CL5 n) =
      (2 * CL5 n) ^^^ (2 * (2 * CL5 n)) ^^^ (4 * (2 * CL5 n)) ^^^ 2 := by
    unfold z5
    rw [two_mul_xor, two_mul_xor, two_mul_xor,
      show 2 * (4 * CL5 n) = 4 * (2 * CL5 n) by ring, show 2 * 1 = 2 by rfl]
  rw [h1, two_mul_CL5_odd h, two_mul_xor, two_mul_xor, four_mul_xor, four_mul_xor]
  unfold z5
  rw [four_mul_xor, four_mul_xor, four_mul_xor]
  rw [show 2 * (4 * n) = 8 * n by ring, show 4 * (2 * n) = 8 * n by ring,
    show 4 * (4 * n) = 16 * n by ring, show 2 * 1 = 2 by rfl, show 4 * 1 = 4 by rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases n.testBit i <;> cases (2 * n).testBit i <;> cases (4 * n).testBit i <;>
    cases (8 * n).testBit i <;> cases (16 * n).testBit i <;>
    cases (1 : ℕ).testBit i <;> cases (2 : ℕ).testBit i <;> cases (4 : ℕ).testBit i <;> rfl

private theorem run_testBit_false : ∀ r n,
    (∀ j < r, CL5^[j] n % 2 = 1) → ∀ i < r, (z5 n).testBit i = false
  | 0, _, _, _, hi => by omega
  | r + 1, n, ho, i, hi => by
    have hn0 : n % 2 = 1 := by simpa using ho 0 (by omega)
    have hnext : ∀ j < r, CL5^[j] (CL5 n) % 2 = 1 := by
      intro j hj
      rw [← Function.iterate_succ_apply CL5 j n]
      exact ho (j + 1) (by omega)
    have ih_r := run_testBit_false r (CL5 n) hnext
    induction i using Nat.strong_induction_on with
    | _ i ih_i =>
      cases i with
      | zero =>
        unfold z5
        rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
          Nat.testBit_zero, testBit_two_mul_zero, testBit_four_mul_zero, testBit_one_zero]
        simp [hn0]
      | succ i =>
        have hstep := congrArg (fun x => x.testBit (i + 1)) (two_mul_z5_CL5 hn0)
        rw [testBit_two_mul_succ, ih_r i (by omega), Nat.testBit_xor] at hstep
        cases i with
        | zero =>
          rw [testBit_four_mul_one] at hstep
          cases hbit : (z5 n).testBit 1 <;> simp [hbit] at hstep ⊢
        | succ i =>
          rw [testBit_four_mul_add_two, ih_i i (by omega) (by omega)] at hstep
          cases hbit : (z5 n).testBit (i + 2) <;> simp [hbit] at hstep ⊢

private theorem dvd_of_testBit_false : ∀ r m,
    (∀ i < r, m.testBit i = false) → 2 ^ r ∣ m
  | 0, _, _ => one_dvd _
  | r + 1, m, h => by
    have h0 : m % 2 = 0 := by
      have hb := h 0 (by omega)
      rw [Nat.testBit_zero] at hb
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · exact hm0
      · simp [hm1] at hb
    have hdiv : 2 ^ r ∣ m / 2 := dvd_of_testBit_false r (m / 2) fun i hi => by
      rw [Nat.testBit_div_two]
      exact h (i + 1) (by omega)
    obtain ⟨q, hq⟩ := hdiv
    refine ⟨q, ?_⟩
    rw [pow_succ', mul_assoc, ← hq]
    omega

/-! ### Part 2: Bit-parity (`popcount mod 2`) invariant on `CL5` cycles -/

private def bitParity (n : ℕ) : Bool :=
  if n = 0 then false else xor (n % 2 == 1) (bitParity (n / 2))
termination_by n
decreasing_by omega

private theorem bitParity_zero : bitParity 0 = false := by
  unfold bitParity; simp

private theorem bitParity_one : bitParity 1 = true := by
  unfold bitParity; simp [bitParity_zero]

private theorem bitParity_two : bitParity 2 = true := by
  unfold bitParity; simp [bitParity_one]

private theorem bitParity_eq (n : ℕ) :
    bitParity n = xor (n % 2 == 1) (bitParity (n / 2)) := by
  by_cases hn : n = 0
  · subst hn; simp [bitParity_zero]
  · conv_lhs => unfold bitParity
    rw [ite_eq_right hn]

private theorem bitParity_two_mul (n : ℕ) : bitParity (2 * n) = bitParity n := by
  rw [bitParity_eq (2 * n)]
  have h1 : (2 * n) % 2 = 0 := by omega
  have h2 : (2 * n) / 2 = n := by omega
  simp [h1, h2]

private theorem bitParity_pow_two_mul (r b : ℕ) : bitParity (2 ^ r * b) = bitParity b := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', mul_assoc, bitParity_two_mul, ih]

private theorem bitParity_xor (a b : ℕ) :
    bitParity (a ^^^ b) = xor (bitParity a) (bitParity b) := by
  have main : ∀ s a b, a + b = s → bitParity (a ^^^ b) = xor (bitParity a) (bitParity b) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro a b hs
      by_cases h0 : a = 0 ∧ b = 0
      · rcases h0 with ⟨rfl, rfl⟩; simp [bitParity_zero]
      · rw [bitParity_eq (a ^^^ b), bitParity_eq a, bitParity_eq b]
        have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.testBit_div_two, Nat.testBit_xor, Nat.testBit_xor,
            Nat.testBit_div_two, Nat.testBit_div_two]
        rw [hdiv, ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl]
        have hmod : ((a ^^^ b) % 2 == 1) = xor (a % 2 == 1) (b % 2 == 1) := by
          have ht := Nat.testBit_xor a b 0
          rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at ht
          rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
          rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hab | hab <;>
          simp [ha, hb, hab] at ht ⊢
        rw [hmod]
        cases (a % 2 == 1) <;> cases (b % 2 == 1) <;>
          cases bitParity (a / 2) <;> cases bitParity (b / 2) <;> rfl
  exact main (a + b) a b rfl

private theorem bitParity_CL5 (n : ℕ) :
    bitParity (CL5 n) = if n % 2 = 0 then bitParity n else true := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [ite_eq_left he, CL5_even he]
    have h := bitParity_two_mul (n / 2)
    rw [show 2 * (n / 2) = n by omega] at h
    exact h.symm
  · rw [ite_eq_right (by omega), ← bitParity_two_mul, two_mul_CL5_odd ho,
      bitParity_xor, bitParity_xor, show 4 * n = 2 * (2 * n) by ring,
      bitParity_two_mul, bitParity_two_mul, bitParity_one]
    cases bitParity n <;> rfl

private theorem bitParity_CL5_iter_true {n : ℕ} (h : bitParity n = true) (k : ℕ) :
    bitParity (CL5^[k] n) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', bitParity_CL5]
    split <;> simp [ih]

private theorem bitParity_z5 {n : ℕ} (h : bitParity n = true) :
    bitParity (z5 n) = false := by
  unfold z5
  rw [bitParity_xor, bitParity_xor, bitParity_xor, bitParity_two_mul,
    show 4 * n = 2 * (2 * n) by ring, bitParity_two_mul, bitParity_two_mul,
    bitParity_one, h]
  rfl

/-! ### Part 3: Degree (`Nat.log 2`) exact accounting and odd-run bound -/

private theorem xor_lt_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  exact Nat.xor_lt_two_pow ha hb

private theorem testBit_log2_self {n : ℕ} (hn : 0 < n) : n.testBit (Nat.log 2 n) = true := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hq : n / 2 ^ Nat.log 2 n = 1 := by
    rw [Nat.pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by simpa using h1) (by simpa [Nat.mul_comm] using h2)
  simp [hq]

private theorem testBit_eq_false_of_lt {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false :=
  Nat.testBit_lt_two_pow h

private theorem pow_le_of_testBit_true {n k : ℕ} (h : n.testBit k = true) : 2 ^ k ≤ n := by
  by_contra hlt
  have hf := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
  rw [h] at hf
  exact Bool.noConfusion hf

private theorem CL5_pos {n : ℕ} (hn : 0 < n) : 0 < CL5 n := by
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · rw [CL5_even he]; omega
  · have h2 : 2 * CL5 n = n ^^^ (4 * n) ^^^ 1 := two_mul_CL5_odd ho
    let d := Nat.log 2 n
    have hlt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hbit : (n ^^^ (4 * n) ^^^ 1).testBit (d + 2) = true := by
      rw [Nat.testBit_xor, Nat.testBit_xor,
        testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
        testBit_four_mul_add_two, testBit_log2_self hn, testBit_one_succ]
      rfl
    have hge : 2 ^ (d + 2) ≤ 2 * CL5 n := by rw [h2]; exact pow_le_of_testBit_true hbit
    have h4 : 4 ≤ 2 ^ (d + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem CL5_iter_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < CL5^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact CL5_pos ih

private theorem log2_CL5_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    Nat.log 2 (CL5 n) + 1 = Nat.log 2 n := by
  rw [CL5_even he]
  have hn2 : 2 ≤ n := by omega
  have h := Nat.log_div_base 2 n
  have hlog : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by simpa using hn2)
  omega

private theorem log2_CL5_odd {n : ℕ} (hn : 0 < n) (ho : n % 2 = 1) :
    Nat.log 2 (CL5 n) = Nat.log 2 n + 1 := by
  let d := Nat.log 2 n
  have hlt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h2 : 2 * CL5 n = n ^^^ (4 * n) ^^^ 1 := two_mul_CL5_odd ho
  have hbit : (n ^^^ (4 * n) ^^^ 1).testBit (d + 2) = true := by
    rw [Nat.testBit_xor, Nat.testBit_xor,
      testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
      testBit_four_mul_add_two, testBit_log2_self hn, testBit_one_succ]
    rfl
  have hlo2 : 2 ^ (d + 2) ≤ 2 * CL5 n := by rw [h2]; exact pow_le_of_testBit_true hbit
  have hlo : 2 ^ (d + 1) ≤ CL5 n := by
    rw [show d + 2 = (d + 1) + 1 by omega, pow_succ'] at hlo2
    omega
  have hhi2 : 2 * CL5 n < 2 ^ (d + 3) := by
    rw [h2]
    apply xor_lt_two_pow
    · apply xor_lt_two_pow
      · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
      · rw [show d + 3 = (d + 1) + 2 by omega, pow_add]
        have : 2 ^ 2 = 4 := by decide
        omega
    · have : 1 < 2 ^ 3 := by decide
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
  have hhi : CL5 n < 2 ^ (d + 2) := by
    rw [show d + 3 = (d + 2) + 1 by omega, pow_succ'] at hhi2
    omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by have := CL5_pos hn; omega) hhi))
    (Nat.le_log_of_pow_le (by decide) hlo)

private theorem log2_CL5_iter_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Nat.log 2 (CL5^[k] n) ≤ Nat.log 2 n + oddCount CL5 n k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [Function.iterate_succ_apply', oddCount]
    have hpos := CL5_iter_pos hn k
    rcases Nat.mod_two_eq_zero_or_one (CL5^[k] n) with he | ho
    · have h1 := log2_CL5_even hpos he
      omega
    · have h1 := log2_CL5_odd hpos ho
      omega

private theorem z5_bounds {n : ℕ} (hn : 0 < n) :
    2 ^ (Nat.log 2 n + 2) ≤ z5 n ∧ z5 n < 2 ^ (Nat.log 2 n + 3) := by
  let d := Nat.log 2 n
  have hlt : n < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hbit : (z5 n).testBit (d + 2) = true := by
    unfold z5
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
      testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))),
      testBit_two_mul_succ, testBit_eq_false_of_lt hlt,
      testBit_four_mul_add_two, testBit_log2_self hn, testBit_one_succ]
    rfl
  constructor
  · exact pow_le_of_testBit_true hbit
  · unfold z5
    apply xor_lt_two_pow
    · apply xor_lt_two_pow
      · apply xor_lt_two_pow
        · exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
        · rw [show d + 3 = (d + 1) + 2 by omega, pow_add]
          have : 2 ^ 2 = 4 := by decide
          omega
      · rw [show d + 3 = (d + 1) + 2 by omega, pow_add]
        have : 2 ^ 2 = 4 := by decide
        omega
    · have : 1 < 2 ^ 3 := by decide
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))

private theorem run_bound_CL5 {u r : ℕ} (hu : 0 < u) (hp : bitParity u = true)
    (ho : ∀ j < r, CL5^[j] u % 2 = 1) :
    r ≤ Nat.log 2 u + 1 ∧ (r = Nat.log 2 u + 1 → z5 u = 3 * 2 ^ (Nat.log 2 u + 1)) := by
  have hdvd : 2 ^ r ∣ z5 u := dvd_of_testBit_false r (z5 u) (run_testBit_false r u ho)
  obtain ⟨b, hb⟩ := hdvd
  have hzb := z5_bounds hu
  have hbpos : 0 < b := by
    by_contra h0
    have : b = 0 := by omega
    subst this
    rw [Nat.mul_zero] at hb
    have hpow : 0 < 2 ^ (Nat.log 2 u + 2) := by positivity
    omega
  have hbpar : bitParity b = false := by
    have h1 := bitParity_z5 hp
    rw [hb, bitParity_pow_two_mul] at h1
    exact h1
  have hb3 : 3 ≤ b := by
    by_contra hlt
    have : b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl
    · rw [bitParity_one] at hbpar; exact Bool.noConfusion hbpar
    · rw [bitParity_two] at hbpar; exact Bool.noConfusion hbpar
  have hle : r ≤ Nat.log 2 u + 1 := by
    by_contra hgt
    have hge : Nat.log 2 u + 2 ≤ r := by omega
    have h1 : 2 ^ (Nat.log 2 u + 2) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hge
    have h2 : 3 * 2 ^ (Nat.log 2 u + 2) ≤ z5 u := by
      rw [hb]
      calc 3 * 2 ^ (Nat.log 2 u + 2) ≤ b * 2 ^ (Nat.log 2 u + 2) := Nat.mul_le_mul_right _ hb3
        _ ≤ b * 2 ^ r := Nat.mul_le_mul_left _ h1
        _ = 2 ^ r * b := Nat.mul_comm _ _
    have h3 : 2 ^ (Nat.log 2 u + 3) = 2 * 2 ^ (Nat.log 2 u + 2) := by
      rw [show Nat.log 2 u + 3 = (Nat.log 2 u + 2) + 1 by omega, pow_succ']
    omega
  refine ⟨hle, fun hreq => ?_⟩
  rw [hreq] at hb
  have h4 : 2 ^ (Nat.log 2 u + 3) = 4 * 2 ^ (Nat.log 2 u + 1) := by
    rw [show Nat.log 2 u + 3 = (Nat.log 2 u + 1) + 2 by omega, pow_add]
    ring
  have hb4 : b < 4 := by
    have hpow : 0 < 2 ^ (Nat.log 2 u + 1) := by positivity
    nlinarith
  have hb3eq : b = 3 := by omega
  rw [hb, hb3eq, Nat.mul_comm]

/-! ### Part 4: Sharp quadratic bound when `z5 u = 3 * 2 ^ (d + 1)` -/

private theorem small_special_bound :
    ∀ u < 64, 3 ≤ u → z5 u = 3 * 2 ^ (Nat.log 2 u + 1) →
      2 * 4 ^ Nat.log 2 u ≤ (u + 1) ^ 2 := by
  decide

private theorem testBit_z5_ge_two (u k : ℕ) :
    (z5 u).testBit (k + 2) = xor (xor (u.testBit (k + 2)) (u.testBit (k + 1))) (u.testBit k) := by
  unfold z5
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    testBit_two_mul_succ, testBit_four_mul_add_two, testBit_one_succ]
  cases u.testBit (k + 2) <;> cases u.testBit (k + 1) <;> cases u.testBit k <;> rfl

private theorem testBit_three_mul_pow (m k : ℕ) :
    (3 * 2 ^ m).testBit k = (k == m || k == m + 1) := by
  rw [Nat.mul_comm, Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases h1 : k < m
  · have hd : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (m - k) = 2 * 2 ^ (m - k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hd, mul_assoc, Nat.mul_div_cancel_left _ (by positivity), h2, mul_assoc,
      show 2 * (2 ^ (m - k - 1) * 3) = 2 * (2 ^ (m - k - 1) * 3) by rfl]
    have hne1 : (k == m) = false := beq_false_of_ne (by omega)
    have hne2 : (k == m + 1) = false := beq_false_of_ne (by omega)
    simp [hne1, hne2]
  · by_cases h2 : k = m
    · subst h2
      rw [Nat.mul_div_cancel_left _ (by positivity)]
      simp
    · by_cases h3 : k = m + 1
      · subst h3
        rw [pow_succ', Nat.mul_comm 2 (2 ^ m), ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel_left _ (by positivity)]
        simp
      · have hgt : m + 2 ≤ k := by omega
        have hlt : 2 ^ m * 3 < 2 ^ k := by
          calc 2 ^ m * 3 < 2 ^ m * 4 := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
            _ = 2 ^ (m + 2) := by rw [pow_add]; ring
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgt
        rw [Nat.div_eq_of_lt hlt]
        have hne1 : (k == m) = false := beq_false_of_ne (by omega)
        have hne2 : (k == m + 1) = false := beq_false_of_ne (by omega)
        simp [hne1, hne2]

private theorem eq_91_of_bits {q : ℕ} (hq : q < 128)
    (b0 : q.testBit 0 = true) (b1 : q.testBit 1 = true) (b2 : q.testBit 2 = false)
    (b3 : q.testBit 3 = true) (b4 : q.testBit 4 = true) (b5 : q.testBit 5 = false)
    (b6 : q.testBit 6 = true) : q = 91 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · interval_cases i <;> first | exact b0 | exact b1 | exact b2 | exact b3 | exact b4 | exact b5 | exact b6
  · have h1 : q.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show q < 2 ^ 7 by omega)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    have h2 : (91 : ℕ).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 91 < 2 ^ 7)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [h1, h2]

private theorem special_square_bound {u : ℕ} (hu : 3 ≤ u)
    (hz : z5 u = 3 * 2 ^ (Nat.log 2 u + 1)) :
    2 * 4 ^ Nat.log 2 u ≤ (u + 1) ^ 2 := by
  by_cases hd : Nat.log 2 u < 6
  · have hlt : u < 64 := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u)
      (show 2 ^ (Nat.log 2 u + 1) ≤ 64 from
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : Nat.log 2 u + 1 ≤ 6)))
    exact small_special_bound u hlt hu hz
  · let s := Nat.log 2 u - 6
    have hd_eq : Nat.log 2 u = s + 6 := by dsimp [s]; omega
    rw [hd_eq] at hz ⊢
    have hult : u < 2 ^ (s + 7) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u
      rwa [hd_eq] at h
    have ub7 : u.testBit (s + 7) = false := Nat.testBit_lt_two_pow hult
    have ub8 : u.testBit (s + 8) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hult (Nat.pow_le_pow_right (by decide) (by omega)))
    have zbit : ∀ k, (z5 u).testBit (k + 2) = ((k + 2) == s + 7 || (k + 2) == s + 8) := by
      intro k
      rw [hz, testBit_three_mul_pow]
    have e6 := zbit (s + 6); rw [testBit_z5_ge_two, ub8, ub7] at e6
    have u6 : u.testBit (s + 6) = true := by revert e6; cases u.testBit (s + 6) <;> simp
    have e5 := zbit (s + 5); rw [testBit_z5_ge_two, ub7, u6] at e5
    have u5 : u.testBit (s + 5) = false := by revert e5; cases u.testBit (s + 5) <;> simp
    have e4 := zbit (s + 4); rw [testBit_z5_ge_two, u6, u5] at e4
    have u4 : u.testBit (s + 4) = true := by
      have hne1 : (s + 4 + 2 == s + 7) = false := beq_false_of_ne (by omega)
      have hne2 : (s + 4 + 2 == s + 8) = false := beq_false_of_ne (by omega)
      rw [hne1, hne2] at e4; revert e4; cases u.testBit (s + 4) <;> simp
    have e3 := zbit (s + 3); rw [testBit_z5_ge_two, u5, u4] at e3
    have u3 : u.testBit (s + 3) = true := by
      have hne1 : (s + 3 + 2 == s + 7) = false := beq_false_of_ne (by omega)
      have hne2 : (s + 3 + 2 == s + 8) = false := beq_false_of_ne (by omega)
      rw [hne1, hne2] at e3; revert e3; cases u.testBit (s + 3) <;> simp
    have e2 := zbit (s + 2); rw [testBit_z5_ge_two, u4, u3] at e2
    have u2 : u.testBit (s + 2) = false := by
      have hne1 : (s + 2 + 2 == s + 7) = false := beq_false_of_ne (by omega)
      have hne2 : (s + 2 + 2 == s + 8) = false := beq_false_of_ne (by omega)
      rw [hne1, hne2] at e2; revert e2; cases u.testBit (s + 2) <;> simp
    have e1 := zbit (s + 1); rw [testBit_z5_ge_two, u3, u2] at e1
    have u1 : u.testBit (s + 1) = true := by
      have hne1 : (s + 1 + 2 == s + 7) = false := beq_false_of_ne (by omega)
      have hne2 : (s + 1 + 2 == s + 8) = false := beq_false_of_ne (by omega)
      rw [hne1, hne2] at e1; revert e1; cases u.testBit (s + 1) <;> simp
    have e0 := zbit s; rw [testBit_z5_ge_two, u2, u1] at e0
    have u0 : u.testBit s = true := by
      have hne1 : (s + 2 == s + 7) = false := beq_false_of_ne (by omega)
      have hne2 : (s + 2 == s + 8) = false := beq_false_of_ne (by omega)
      rw [hne1, hne2] at e0; revert e0; cases u.testBit s <;> simp
    let q := u / 2 ^ s
    have hq_bit (j : ℕ) : q.testBit j = u.testBit (s + j) := by
      dsimp [q]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add]
    have hq_lt : q < 128 := by
      dsimp [q]
      apply Nat.div_lt_of_lt_mul
      rw [show 2 ^ s * 128 = 2 ^ (s + 7) by rw [pow_add]; ring]
      exact hult
    have hq91 : q = 91 := eq_91_of_bits hq_lt
      (by rw [hq_bit, Nat.add_zero]; exact u0) (by rw [hq_bit]; exact u1)
      (by rw [hq_bit]; exact u2) (by rw [hq_bit]; exact u3)
      (by rw [hq_bit]; exact u4) (by rw [hq_bit]; exact u5) (by rw [hq_bit]; exact u6)
    have hule : 91 * 2 ^ s ≤ u := by
      have h : q * 2 ^ s ≤ u := Nat.div_mul_le_self u (2 ^ s)
      rwa [hq91] at h
    calc 2 * 4 ^ (s + 6)
        = 8192 * 4 ^ s := by rw [pow_add]; ring
      _ ≤ 8281 * 4 ^ s := Nat.mul_le_mul_right _ (by decide)
      _ = (91 * 2 ^ s) ^ 2 := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm s 2, pow_mul, show 2 ^ 2 = 4 by decide]; ring
      _ ≤ u ^ 2 := Nat.pow_le_pow_left hule 2
      _ ≤ (u + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2

/-! ### Part 5: Telescoping induction and cycle rotation (mirroring `S0108`/`S0114`) -/

private def switches (x k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1)).card

private theorem switches_mono (x : ℕ) {i k : ℕ} (h : i ≤ k) :
    switches x i ≤ switches x k :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

private theorem switches_succ (x k : ℕ) (he : CL5^[k] x % 2 = 0)
    (ho : CL5^[k + 1] x % 2 = 1) : switches x (k + 1) = switches x k + 1 := by
  have hrange : Finset.range (k + 1) = insert k (Finset.range k) := by
    apply Finset.ext; intro j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  unfold switches
  rw [hrange, Finset.filter_insert, ite_eq_left ⟨he, ho⟩, Finset.card_insert_of_notMem]
  intro hm
  exact Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

private theorem sum_range_shift_of_periodic (g : ℕ → ℕ) {p : ℕ}
    (hg : ∀ i, g (i + p) = g i) : ∀ r, ∑ i ∈ range p, g (r + i) = ∑ i ∈ range p, g i := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · simp [hp]
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ']
    have hidx (i : ℕ) : r + 1 + i = r + (i + 1) := by omega
    simp only [hidx, hg, Nat.add_zero]

private theorem switches_rotate {x p : ℕ} (h : CL5^[p] x = x) (r : ℕ) :
    switches (CL5^[r] x) p = switches x p := by
  let g : ℕ → ℕ := fun i => if CL5^[i] x % 2 = 0 ∧ CL5^[i + 1] x % 2 = 1 then 1 else 0
  have step (i : ℕ) : CL5^[i + p] x = CL5^[i] x := by rw [Function.iterate_add_apply, h]
  have hg (i : ℕ) : g (i + p) = g i := by
    have hnext : CL5^[i + p + 1] x = CL5^[i + 1] x := by
      rw [show i + p + 1 = (i + 1) + p by omega, step]
    simp only [g, hnext, step]
  have hs := sum_range_shift_of_periodic g hg r
  unfold switches
  rw [Finset.card_filter, Finset.card_filter]
  convert hs using 1
  apply Finset.sum_congr rfl
  intro i _
  have hfirst : CL5^[r + i] x = CL5^[i] (CL5^[r] x) := by
    rw [Nat.add_comm r i, Function.iterate_add_apply]
  have hnext : CL5^[r + i + 1] x = CL5^[i + 1] (CL5^[r] x) := by
    rw [show r + i + 1 = (i + 1) + r by omega, Function.iterate_add_apply]
  simp only [g, hfirst, hnext]

private theorem oddCount_add (x a b : ℕ) :
    oddCount CL5 x (a + b) = oddCount CL5 x a + oddCount CL5 (CL5^[a] x) b := by
  induction b with
  | zero => simp [oddCount]
  | succ b ih =>
    rw [Nat.add_succ, oddCount, oddCount, ih, Nat.add_assoc,
      show CL5^[a + b] x = CL5^[b] (CL5^[a] x) by rw [Nat.add_comm a b, Function.iterate_add_apply]]

private theorem odd_suffix_count (n i r : ℕ)
    (ho : ∀ j < r, CL5^[i + j] n % 2 = 1) :
    oddCount CL5 n (i + r) = oddCount CL5 n i + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.add_succ, oddCount, ho r (by omega), ih (fun j hj => ho j (by omega))]
    omega

private theorem suffix_cut (n k : ℕ) (hk : CL5^[k] n % 2 = 1) :
    ∃ i ≤ k, (∀ j, i ≤ j → j ≤ k → CL5^[j] n % 2 = 1) ∧
      (0 < i → CL5^[i - 1] n % 2 = 0) := by
  classical
  let P (i : ℕ) := ∀ j, i ≤ j → j ≤ k → CL5^[j] n % 2 = 1
  have hPk : P k := fun j h1 h2 => by rwa [Nat.le_antisymm h2 h1]
  have hex : ∃ i, P i := ⟨k, hPk⟩
  let i := Nat.find hex
  have hi : P i := Nat.find_spec hex
  refine ⟨i, Nat.find_min' hex hPk, hi, ?_⟩
  intro hip
  by_cases he : CL5^[i - 1] n % 2 = 0
  · exact he
  exfalso
  have ho : CL5^[i - 1] n % 2 = 1 := by omega
  have hp : P (i - 1) := by
    intro j hj1 hj2
    by_cases hj : i ≤ j
    · exact hi j hj hj2
    · rwa [show j = i - 1 by omega]
  exact (Nat.not_lt.mpr (Nat.find_min' hex hp)) (by change i - 1 < i; omega)

private theorem budget_CL5 {y : ℕ} (hy : 3 ≤ y) (hpar : ∀ t, bitParity (CL5^[t] y) = true) :
    ∃ M : ℕ, 2 ^ M ≤ (y + 1) ^ 2 ∧
      ∀ k, Nat.log 2 y + oddCount CL5 y k ≤ M * 2 ^ switches y k := by
  classical
  let d := Nat.log 2 y
  let spec : Prop := ∀ j < d + 1, CL5^[j] y % 2 = 1
  let M : ℕ := if spec then 2 * d + 1 else 2 * d
  have hMpow : 2 ^ M ≤ (y + 1) ^ 2 := by
    by_cases hs : spec
    · simp only [M, ite_eq_left hs]
      have hrb := (run_bound_CL5 (by omega : 0 < y) (hpar 0) hs).2 rfl
      have hsq := special_square_bound hy hrb
      have hpow : 2 ^ (2 * d + 1) = 2 * 4 ^ d := by
        rw [pow_succ', pow_mul, show 2 ^ 2 = 4 by decide]
      rw [hpow]
      exact hsq
    · simp only [M, ite_eq_right hs]
      have h1 : 2 ^ d ≤ y := Nat.pow_log_le_self 2 (by omega)
      calc 2 ^ (2 * d) = (2 ^ d) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ y ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ (y + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  refine ⟨M, hMpow, ?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ p ih =>
    cases p with
    | zero =>
      simp only [oddCount, Nat.add_zero]
      have h2d : d ≤ M := by
        dsimp [M]; split <;> omega
      exact h2d.trans (Nat.le_mul_of_pos_right M (by positivity))
    | succ k =>
      by_cases he : CL5^[k] y % 2 = 0
      · rw [oddCount, he, Nat.add_zero]
        exact (ih k (by omega)).trans
          (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) (switches_mono y (by omega))))
      · have hk : CL5^[k] y % 2 = 1 := by omega
        obtain ⟨i, hik, hall, hprev⟩ := suffix_cut y k hk
        let r := k + 1 - i
        have hir : i + r = k + 1 := by dsimp [r]; omega
        have hor : ∀ j < r, CL5^[i + j] y % 2 = 1 := fun j hj => hall (i + j) (by omega) (by omega)
        have hcount := odd_suffix_count y i r hor
        rw [hir] at hcount
        rw [hcount]
        cases i with
        | zero =>
          simp only [oddCount, Nat.zero_add]
          have hrb := (run_bound_CL5 (by omega : 0 < y) (hpar 0) (by simpa using hor)).1
          have hleM : d + r ≤ M := by
            by_cases hreq : r = d + 1
            · have hs : spec := by
                intro j hj
                rw [← hreq] at hj
                simpa using hor j hj
              simp only [M, ite_eq_left hs]
              omega
            · have : r ≤ d := by omega
              dsimp [M]; split <;> omega
          exact hleM.trans (Nat.le_mul_of_pos_right M (by positivity))
        | succ s =>
          have hs : CL5^[s] y % 2 = 0 := by simpa using hprev (by omega)
          have hsw := switches_succ y s hs (hall (s + 1) (le_refl _) hik)
          have hms := switches_mono y (show s + 1 ≤ k + 1 by omega)
          rw [hsw] at hms
          have hpos_s : 0 < CL5^[s] y := CL5_iter_pos (by omega) s
          have hpos_s1 : 0 < CL5^[s + 1] y := CL5_iter_pos (by omega) (s + 1)
          have hlog_step : Nat.log 2 (CL5^[s + 1] y) + 1 = Nat.log 2 (CL5^[s] y) := by
            rw [Function.iterate_succ_apply']
            exact log2_CL5_even hpos_s hs
          have hhor' : ∀ j < r, CL5^[j] (CL5^[s + 1] y) % 2 = 1 := by
            intro j hj
            rw [← Function.iterate_add_apply, Nat.add_comm j (s + 1)]
            exact hor j hj
          have hr := (run_bound_CL5 hpos_s1 (hpar (s + 1)) hhor').1
          have hlog_le := log2_CL5_iter_le (by omega : 0 < y) s
          have hr_le : r ≤ d + oddCount CL5 y s := by omega
          have hcnt_s : oddCount CL5 y (s + 1) = oddCount CL5 y s := by
            rw [oddCount, hs, Nat.add_zero]
          rw [hcnt_s]
          have ihs := ih s (by omega)
          calc d + (oddCount CL5 y s + r)
              = (d + oddCount CL5 y s) + r := by omega
            _ ≤ (d + oddCount CL5 y s) + (d + oddCount CL5 y s) := Nat.add_le_add_left hr_le _
            _ = 2 * (d + oddCount CL5 y s) := by omega
            _ ≤ 2 * (M * 2 ^ switches y s) := Nat.mul_le_mul_left 2 ihs
            _ = M * 2 ^ (switches y s + 1) := by rw [pow_succ]; ring
            _ ≤ M * 2 ^ switches y (k + 1) :=
                Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide) hms)

private theorem iter_period {x p : ℕ} (h : CL5^[p] x = x) : ∀ q, CL5^[p * q] x = x
  | 0 => rfl
  | q + 1 => by rw [Nat.mul_succ, Function.iterate_add_apply, h, iter_period h q]

private theorem no_small_cycle {y : ℕ} (hy : y < 3) :
    ∀ t, CL5^[t] y < 3 := by
  intro t
  have hstep : ∀ u < 3, CL5 u < 3 := by decide
  induction t with
  | zero => exact hy
  | succ t ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

theorem main : Collatz.S.S0129 := by
  intro x p hx hp hper
  have hmod (j : ℕ) : CL5^[j] x = CL5^[j % p] x := by
    conv_lhs => rw [← Nat.mod_add_div j p, Function.iterate_add_apply, iter_period hper]
  let values := (Finset.range p).image (fun i => CL5^[i] x)
  have hxmem : x ∈ values := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩
  have hne : values.Nonempty := ⟨x, hxmem⟩
  let y := values.min' hne
  have hymem : y ∈ values := Finset.min'_mem values hne
  obtain ⟨i0, _, hiy⟩ := Finset.mem_image.mp hymem
  have hmin (j : ℕ) : y ≤ CL5^[j] x := by
    rw [hmod]
    exact Finset.min'_le values _
      (Finset.mem_image.mpr ⟨j % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩)
  have hle : y ≤ x := Finset.min'_le values _ hxmem
  have horb (j : ℕ) : CL5^[j] y = CL5^[j + i0] x := by rw [← hiy, Function.iterate_add_apply]
  have hyper : CL5^[p] y = y := by
    rw [horb, Nat.add_comm p i0, Function.iterate_add_apply, hper, hiy]
  have hymin (j : ℕ) : y ≤ CL5^[j] y := by rw [horb]; exact hmin _
  have hy3 : 3 ≤ y := by
    by_contra hlt
    have hsmall := no_small_cycle (by omega : y < 3) (p - i0 % p)
    have hxreach : CL5^[p - i0 % p] y = x := by
      rw [horb, hmod]
      have : (p - i0 % p + i0) % p = 0 := by
        have h1 : i0 % p < p := Nat.mod_lt _ hp
        have h2 : p - i0 % p + i0 = p * (i0 / p + 1) := by
          have hdm := Nat.div_add_mod i0 p
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [h2, Nat.mul_mod_right]
      rw [this]; rfl
    omega
  have hodd_eq : oddCount CL5 y p = oddCount CL5 x p := by
    have h1 := oddCount_add x i0 p
    have h2 := oddCount_add x p i0
    rw [hiy] at h1
    rw [hper, Nat.add_comm p i0] at h2
    omega
  have hsw_eq : switches y p = switches x p := by rw [← hiy, switches_rotate hper]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hstart : y % 2 = 1 := by
    by_contra ho
    have he : y % 2 = 0 := by omega
    have h1 : CL5 y = y / 2 := CL5_even he
    have hmin1 : y ≤ CL5 y := by simpa using hymin 1
    omega
  have hlast : CL5^[k] y % 2 = 0 := by
    by_contra he
    have ho : CL5^[k] y % 2 = 1 := by omega
    have hpos_k : 0 < CL5^[k] y := CL5_iter_pos (by omega) k
    have hlog := log2_CL5_odd hpos_k ho
    have hend : CL5 (CL5^[k] y) = y := by simpa only [Function.iterate_succ_apply'] using hyper
    rw [hend] at hlog
    have hmin_k : y ≤ CL5^[k] y := hymin k
    have hlog_le : Nat.log 2 y ≤ Nat.log 2 (CL5^[k] y) := Nat.log_mono_right hmin_k
    omega
  have hpar : ∀ t, bitParity (CL5^[t] y) = true := by
    have hpar1 : bitParity (CL5 y) = true := by rw [bitParity_CL5, ite_eq_right (by omega)]
    have hpar_y : bitParity y = true := by
      have h1 : CL5^[k] (CL5 y) = y := by
        rw [← Function.iterate_succ_apply CL5 k y]; exact hyper
      rw [← h1]
      exact bitParity_CL5_iter_true hpar1 k
    exact bitParity_CL5_iter_true hpar_y
  obtain ⟨M, hMpow, hbudget⟩ := budget_CL5 hy3 hpar
  have hcut : oddCount CL5 y (k + 1) = oddCount CL5 y k := by rw [oddCount, hlast, Nat.add_zero]
  have hcutSw := switches_succ y k hlast (by rwa [hyper])
  have hK : oddCount CL5 x (k + 1) ≤ M * 2 ^ switches y k := by
    rw [← hodd_eq, hcut]
    exact (Nat.le_add_left _ _).trans (hbudget k)
  calc 2 ^ oddCount CL5 x (k + 1)
      ≤ 2 ^ (M * 2 ^ switches y k) := Nat.pow_le_pow_right (by decide) hK
    _ = (2 ^ M) ^ (2 ^ switches y k) := pow_mul 2 M _
    _ ≤ ((y + 1) ^ 2) ^ (2 ^ switches y k) := Nat.pow_le_pow_left hMpow _
    _ = (y + 1) ^ (2 ^ (switches y k + 1)) := by
        rw [← pow_mul, pow_succ']
    _ = (y + 1) ^ (2 ^ switches x (k + 1)) := by rw [← hcutSw, hsw_eq]
    _ ≤ (x + 1) ^ (2 ^ switches x (k + 1)) :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) _

end Collatz.P.S0129Aux

theorem Collatz.P.S0129 : Collatz.S.S0129 := Collatz.P.S0129Aux.main
