import Bins.Mean
import Bins.Bounds
import Bins.Exact
import Bins.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# The recourse of d-split against an adaptive adversary

There are n balls and n bins. The trace R records the total number of balls
moved up to the deletion that leaves r bins, as R r. The files to read first are

* Draw.lean: finite uniform laws, independent and distinct targets (Draw),
* Charge.lean: the even splits into d groups (Groups),
* Landing.lean: what the loads are after the groups have landed (land),
* Game.lean: the game (Play), From for a given start with all balls placed,
  Standard for n independent uniform balls or one ball per bin.

A law P with Play ... P is the law of the trace under one strategy of the
adversary. All bounds hold for every such P with the same constants.
The constants are c = log 2, h = log (3/2), L = log 4,
kap d = min (L * d) 10.6 and scale n d = 4 * L * d * n, and F x is the sum of
x_i * log x_i.
-/

namespace Bins
noncomputable section
open Real Finset

variable {n d r : ℕ} {P : Law Trace}

/-- Theorem 1(a). Expected moves, from a uniform start or one ball per bin. -/
theorem expected_moves (hn : 2 ≤ n) (hd : 2 ≤ d) (hp : Standard n d P) (hr : r ≤ n) :
    h * P.E (fun R => R r) ≤ (n - 1) + ∑ i ∈ Ico r n, (c + kap d * n / i) := by
  have hn' : 0 < n := by omega
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  rcases hp with hi | hf
  · refine (hi.mean_start hd hn' le_rfl (by simp) hr).trans_eq ?_
    have : (n : ℝ) ≠ 0 := by positivity
    simp only [pairs, Nat.cast_zero, zero_mul, sum_const_zero, mul_zero, sub_self, sub_zero, zero_add]
    rw [mul_div_cancel_left₀ _ this]
    rfl
  · have h0 := Play.mean_from hf hd hn' le_rfl (by simp) hr
    simp only [F, f, Nat.cast_one, log_one, mul_zero, sum_const_zero, Nat.cast_zero, zero_add] at h0
    exact h0.trans (le_add_of_nonneg_left (by linarith only [h1]))

/-- Theorem 1(a), the closed form once half of the bins are gone. -/
theorem expected_order (hn : 2 ≤ n) (hd : 2 ≤ d) (hp : Standard n d P)
    (hr : 1 ≤ r) (hu : 2*r ≤ n) :
    h * P.E (fun R => R r) ≤ 4 * kap d * n * log ((n : ℝ)/r) := by
  have h0 := expected_moves hn hd hp (show r ≤ n by omega)
  have h1 := allow_le (d := d) hr (show r ≤ n by omega)
  have hl : log 2 ≤ log ((n : ℝ)/r) := log_le_log (by norm_num)
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hu))
  have h2 := log_two_gt_d9
  have hL : L = 2 * log 2 := by
    rw [show L = log ((2 : ℝ)^2) by norm_num [L], log_pow]
    norm_num
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLd : (2.77 : ℝ) ≤ kap d := by
    refine le_min ?_ (by norm_num)
    rw [hL]
    nlinarith only [h2, hd']
  have h3 : (1 : ℝ) ≤ 1.443 * log ((n : ℝ)/r) := by linarith only [hl, h2]
  have h4 : c ≤ log ((n : ℝ)/r) := hl
  have h5 : 1 + c ≤ kap d * (0.9 * log ((n : ℝ)/r)) := by
    have := mul_le_mul_of_nonneg_right hLd (show 0 ≤ 0.9 * log ((n : ℝ)/r) by linarith only [h3])
    linarith only [this, h3, h4]
  have h6 : (1 + c) + kap d * (1 + log ((n : ℝ)/r)) ≤ 4 * (kap d * log ((n : ℝ)/r)) := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ kap d by linarith only [hLd])
    have h7 : 0 ≤ kap d * log ((n : ℝ)/r) :=
      mul_nonneg (by linarith only [hLd]) (by linarith only [h3])
    linarith only [this, h5, h7]
  have h8 := mul_le_mul_of_nonneg_right h6 hN
  unfold allow at h1
  linarith only [h0, h1, h8]

/-- Theorem 1(b). One exceptional event of probability at most 152/n covers
all 1 ≤ r ≤ n. -/
theorem all_moves (hn : 2 ≤ n) (hd : 2 ≤ d) (hp : Standard n d P) :
    prob P (Ever (fun r m =>
      scale n d * (log 2 + 13 * log (2 * (n : ℝ)/r)) < h * m) n) ≤ 152 / n := by
  have hn' : 0 < n := by omega
  rcases hp with hi | hf
  · exact hi.simultaneous hd hn' le_rfl (by simp) (by linarith) (by simp [F, f])
      (by simp [V, S])
  · exact Play.simultaneous hf hd hn' le_rfl (by simp) (by simp; linarith) (by simp [F, f])
      (by simp [V, S]; field_simp; exact le_rfl)

/-- Theorem 1(b), the closed form once half of the bins are gone. -/
theorem deep_horizons (hn : 2 ≤ n) (hd : 2 ≤ d) (hp : Standard n d P) :
    prob P (fun R => ∃ r : ℕ, 1 ≤ r ∧ 2*r ≤ n ∧
      27 * scale n d * log ((n : ℝ)/r) < h * R r) ≤ 152 / n := by
  have hc := scale_pos (by omega : 0 < n) hd
  refine le_trans (prob_mono ?_) (all_moves hn hd hp)
  rintro R ⟨r, hr, hu, hh⟩
  refine ⟨r, hr, by omega, ?_⟩
  change scale n d * (log 2 + 13 * log (2 * (n : ℝ)/r)) < h * R r
  have h2 : log 2 ≤ log ((n : ℝ)/r) := log_le_log (by norm_num)
    ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hu))
  rw [mul_div_assoc, log_mul (by norm_num) (by positivity)]
  linarith only [hh, mul_le_mul_of_nonneg_left h2 hc.le]

/-- Theorem 1(c). One strategy, always deleting a fullest bin, costs at least
the sum of the averages at every horizon. This holds from every placement and
from the uniform start. It also shows that plays exist. -/
theorem matching (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∀ x : Loads n, (∑ i, x i) = n → ∃ P, From d x P ∧ prob P (Forced n n 0) = 1) ∧
    (∃ P, Play n d n (fun _ : Fin n => 0) 0 P ∧ prob P (Forced n n 0) = 1) := by
  let : NeZero n := ⟨by omega⟩
  exact ⟨fun x hx => fullest (by omega) (by omega) x hx 0,
    fill_fullest (by omega) n _ (by simp)⟩

/-- The same in the mean, and as a logarithm. -/
theorem matching_mean (hP : prob P (Forced n n 0) = 1) (hr : 1 ≤ r) (hu : r ≤ n) :
    (n : ℝ)/2 * log ((n : ℝ)/r) ≤ ∑ j ∈ Ico r n, (n : ℝ)/(j+1) ∧
    ∑ j ∈ Ico r n, (n : ℝ)/(j+1) ≤ P.E (fun R => R r) := by
  classical
  refine ⟨half_log hr hu, ?_⟩
  let a := ∑ j ∈ Ico r n, (n : ℝ)/(j+1)
  have ht (R : Trace) : a * (if Forced n n 0 R then 1 else 0) ≤ R r := by
    split
    · rename_i hh
      simpa [a] using hh r hr hu
    · simp
  have hh := P.mono ht
  rw [Law.scale] at hh
  unfold prob at hP
  rwa [hP, mul_one] at hh

/-- Theorem 2(a). Expected moves from an arbitrary placement x. -/
theorem expected_from (hn : 2 ≤ n) (hd : 2 ≤ d) (x : Loads n)
    (hx : ∑ i, x i = n) (hp : From d x P) (hr : r ≤ n) :
    h * P.E (fun R => R r) ≤ F x + ∑ i ∈ Ico r n, (c + kap d * n / i) := by
  have h0 := Play.mean_from hp hd (by omega) le_rfl hx hr
  simpa [allow] using h0

/-- Theorem 2(b). The exponential tail holds for all horizons together. -/
theorem arbitrary_start (hn : 2 ≤ n) (hd : 2 ≤ d) (x : Loads n)
    (hx : ∑ i, x i = n) (hp : From d x P) (z : ℝ) :
    prob P (Ever (fun r m =>
      F x + c*n + L*n * ((exp 1 - 1) * d * (1 + log ((n : ℝ)/r)) + z) < h*m) n)
      ≤ exp (-z) :=
  exact_crossing (by omega) hd x hx hp z

/-- Theorem 2(c). Down to one bin, from every placement. -/
theorem one_survivor (hn : 2 ≤ n) (hd : 2 ≤ d) (x : Loads n)
    (hx : ∑ i, x i = n) (hp : From d x P) :
    h * P.E (fun R => R 1) ≤ (2 + 3 * kap d) * n * log n ∧
    ∀ b : ℝ, 0 < b → prob P (fun R =>
      (2 + L * (3*rate d + b)) * n * log n < h * R 1) ≤ (n : ℝ)^(-b) := by
  have hf := F_cap x hx
  have h1 : 1 ≤ n := by omega
  have hL := L_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : c ≤ log n := log_le_log (by norm_num) hn2
  have hl : 1 ≤ 2 * log n := by linarith only [hlog, log_two_gt_d9, show c = log 2 from rfl]
  constructor
  · have hh := expected_from hn hd x hx hp h1
    have ha := allow_le (d := d) le_rfl h1
    unfold allow at ha
    rw [Nat.cast_one, div_one] at ha
    have hb := mul_le_mul_of_nonneg_left hl (show 0 ≤ kap d * n from mul_nonneg (kap_nonneg d) (Nat.cast_nonneg n))
    linarith only [hh, ha, hf, hb, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]
  intro b _
  rw [Real.rpow_def_of_pos (by positivity), mul_neg, mul_comm (log (n : ℝ)) b]
  refine le_trans (prob_mono ?_) (arbitrary_start hn hd x hx hp (b * log n))
  intro R hR
  refine ⟨1, le_rfl, h1, ?_⟩
  simp only [Nat.cast_one, div_one]
  have hbig := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show 0 ≤ L*n by positivity) (rate_nonneg d))
  unfold rate at *
  linarith only [hR, hf, hbig, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) n)]

/-! ## A million balls -/

lemma log_million : log (1000000 : ℝ) ≤ 13.81608 := by
  have h0 := log_le_sub_one_of_pos (show (0 : ℝ) < 1000/1024 by norm_num)
  have h1 : log (1000000 : ℝ) = 2 * (10 * log 2 + log (1000/1024)) := by
    rw [log_div (by norm_num) (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, log_pow,
      show (1000000 : ℝ) = 1000^2 by norm_num, log_pow]
    push_cast
    ring
  rw [h1]
  linarith only [h0, log_two_lt_d9]

lemma h_lower : 0.40542 ≤ h := by
  have h0 := log_le_log (show (0 : ℝ) < 2^31 by norm_num)
    (show (2 : ℝ)^31 ≤ (3/2)^53 by norm_num)
  rw [log_pow, log_pow] at h0
  push_cast at h0
  unfold h
  linarith only [h0, log_two_gt_d9]

lemma L_upper : L ≤ 1.386295 := by
  rw [show L = log ((2 : ℝ)^2) by norm_num [L], log_pow]
  push_cast
  linarith only [log_two_lt_d9]

lemma harmonic_sum (n : ℕ) : ∑ i ∈ Ico 1 (n+1), (1 : ℝ)/i = (harmonic n : ℝ) := by
  rw [sum_Ico_eq_sum_range, harmonic]
  push_cast
  simp only [one_div, add_comm]

lemma million_sum : ∑ i ∈ Ico (1 : ℕ) 1000000, (1 : ℝ)/i ≤ 14.48275 := by
  rw [show (1000000 : ℕ) = 999999 + 1 by norm_num, harmonic_sum]
  have h0 := (strictAnti_eulerMascheroniSeq'.antitone (show 6 ≤ 999999 by norm_num)).trans_lt
    eulerMascheroniSeq'_six_lt_two_thirds
  unfold eulerMascheroniSeq' at h0
  rw [ite_eq_right (by norm_num)] at h0
  have h1 : log ((999999 : ℕ) : ℝ) ≤ 13.81608 :=
    (log_le_log (by norm_num) (by norm_num)).trans log_million
  generalize log ((999999 : ℕ) : ℝ) = a at *
  linarith only [h0, h1]

/-- The example. A million bins hold one ball each, and every deleted load is
split into two halves, until one bin is left. Every adversary gets at most
101 moves per ball in the mean, and at most 224 except with probability at
most one in a million. Some adversary always gets at least 13. -/
theorem million :
    (∀ P, From 2 (fun _ : Fin 1000000 => 1) P →
      P.E (fun R => R 1) ≤ 101 * 1000000 ∧
      prob P (fun R => (224 * 1000000 : ℝ) < R 1) ≤ 1 / 1000000) ∧
    ∃ P, From 2 (fun _ : Fin 1000000 => 1) P ∧
      prob P (fun R => (13 * 1000000 : ℝ) ≤ R 1) = 1 := by
  have hF : F (fun _ : Fin 1000000 => 1) = 0 := by simp [F, f]
  have hx : ∑ _i : Fin 1000000, 1 = 1000000 := by simp
  have hh := h_lower
  have hL := L_upper
  have hL' := L_pos
  have hc : c ≤ 0.693148 := by linarith only [log_two_lt_d9, show c = log 2 from rfl]
  refine ⟨fun P hp => ⟨?_, ?_⟩, ?_⟩
  · have h0 := expected_from (r := 1) (by norm_num) le_rfl _ hx hp (by norm_num)
    rw [hF, zero_add, sum_add_distrib] at h0
    have h1 : ∑ i ∈ Ico (1 : ℕ) 1000000, kap 2 * ((1000000 : ℕ) : ℝ) / (i : ℝ) =
        kap 2 * (1000000 * ∑ i ∈ Ico (1 : ℕ) 1000000, (1 : ℝ)/i) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [h1, sum_const, Nat.card_Ico, nsmul_eq_mul] at h0
    have hm := million_sum
    have hm' : 0 ≤ ∑ i ∈ Ico (1 : ℕ) 1000000, (1 : ℝ)/i :=
      sum_nonneg fun i _ => div_nonneg zero_le_one (Nat.cast_nonneg i)
    generalize ∑ i ∈ Ico (1 : ℕ) 1000000, (1 : ℝ)/i = H at *
    have hk : kap 2 ≤ 2.77259 := (min_le_left _ _).trans (by push_cast; linarith only [hL])
    have h2 : kap 2 * (1000000 * H) ≤ 2.77259 * (1000000 * 14.48275) :=
      mul_le_mul hk (by linarith only [hm]) (by linarith only [hm']) (by norm_num)
    norm_num at h0 h2
    by_contra! hb
    have h3 := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 101000000 by norm_num)
    have h4 := mul_le_mul_of_nonneg_left hb.le h_pos.le
    linarith only [h0, h2, h3, h4, hc]
  · have h0 := arbitrary_start (by norm_num) le_rfl _ hx hp (log 1000000)
    rw [exp_neg, exp_log (by norm_num), ← one_div] at h0
    refine le_trans (prob_mono ?_) h0
    intro R hR
    refine ⟨1, le_rfl, by norm_num, ?_⟩
    rw [hF]
    push_cast
    rw [div_one]
    have h1 := log_million
    have h2 : exp 1 - 1 ≤ 1.7182819 := by linarith only [exp_one_lt_d9]
    have h3 := mul_le_mul h2 (show 1 + log (1000000 : ℝ) ≤ 14.81608 by linarith only [h1])
      (by linarith only [log_nonneg (show (1 : ℝ) ≤ 1000000 by norm_num)]) (by norm_num)
    have h4 : (exp 1 - 1) * 2 * (1 + log 1000000) + log 1000000 ≤ 64.74 := by
      norm_num at h3
      linarith only [h1, h3]
    have h5 := mul_le_mul_of_nonneg_left h4 hL'.le
    have h6 := mul_le_mul_of_nonneg_right hL (show (0 : ℝ) ≤ 64.74 by norm_num)
    have h7 := mul_le_mul_of_nonneg_left hR.le h_pos.le
    have h8 := mul_le_mul_of_nonneg_right hh (show (0 : ℝ) ≤ 224000000 by norm_num)
    norm_num at h6 h7 h8 ⊢
    linarith only [h5, h6, h7, h8, hc]
  · obtain ⟨P, hp, hf⟩ := (matching (n := 1000000) (d := 2) (by norm_num) le_rfl).1 _ hx
    refine ⟨P, hp, prob_one hf fun R hR => ?_⟩
    have h0 := hR 1 le_rfl (by norm_num)
    refine le_trans ?_ h0
    have h1 : ∑ j ∈ Ico (1 : ℕ) 1000000, ((1000000 : ℕ) : ℝ)/((j : ℝ)+1) =
        1000000 * (∑ i ∈ Ico (1 : ℕ) (1000000+1), (1 : ℝ)/i - 1) := by
      rw [sum_eq_sum_Ico_succ_bot (by norm_num : 1 < 1000000+1), ← sum_Ico_add' _ 1 1000000 1,
        Nat.cast_one, div_one, add_sub_cancel_left, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      push_cast
      ring
    rw [h1, harmonic_sum]
    have h2 := one_half_lt_eulerMascheroniSeq_six.trans_le
      (strictMono_eulerMascheroniSeq.monotone (show 6 ≤ 1000000 by norm_num))
    unfold eulerMascheroniSeq at h2
    have h3 : (13.57 : ℝ) ≤ log (((1000000 : ℕ) : ℝ) + 1) := by
      have h4 := log_le_log (show (0 : ℝ) < 2^19 * (3/2) by norm_num)
        (show (2 : ℝ)^19 * (3/2) ≤ ((1000000 : ℕ) : ℝ) + 1 by norm_num)
      rw [log_mul (by norm_num) (by norm_num), log_pow] at h4
      push_cast at h4 ⊢
      have h5 : 0.40542 ≤ log (3/2) := hh
      linarith only [h4, h5, log_two_gt_d9]
    push_cast at h2 h3 ⊢
    linarith only [h2, h3]

#print axioms expected_moves
#print axioms expected_order
#print axioms all_moves
#print axioms deep_horizons
#print axioms matching
#print axioms matching_mean
#print axioms expected_from
#print axioms arbitrary_start
#print axioms one_survivor
#print axioms million

end
end Bins
