import Bins.Game
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The expected number of moves

The deletion that leaves i bins adds at most c + kap d*n/i in the mean to the
sum of the loads' x log x plus h times the moves. Here kap d is the smaller
one of L*d and 10.6, so one constant serves all numbers of groups.
-/

namespace Bins
noncomputable section
open Real Finset

variable {n d s j m r : ℕ} {P : Law Trace} {x : Loads s}

def kap (d : ℕ) : ℝ := min (L * d) 10.6

lemma kap_nonneg (d : ℕ) : 0 ≤ kap d :=
  le_min (mul_nonneg L_pos.le (Nat.cast_nonneg d)) (by norm_num)

/-- Allowance for the deletions that leave t-1, ..., r bins. -/
def allow (n d r t : ℕ) : ℝ := ∑ i ∈ Ico r t, (c + kap d * n / i)

/-- The potential, switched off below r bins. -/
def level (n d r : ℕ) (t a _v : ℝ) : ℝ :=
  if r ≤ ⌊t⌋₊ then 4 * L * d * n * a + allow n d r ⌊t⌋₊ else 0

lemma undo_scale (hn : 0 < n) (hd : 2 ≤ d) (x : Loads s) (m : ℕ) :
    4 * L * d * n * D n d x m = F x + h * m := by
  have := L_pos
  have : 0 < d := by omega
  unfold D
  field_simp

lemma charge_mean {p : Law (Targets d s)} {hs : 0 < s} (x : Loads s) {k : ℕ}
    (g : Groups d k) (hx : (∑ i, x i) + k = n) (hp : Draw d hs p) :
    p.E (fun I => charge x g I) ≤ d * n / s := by
  rw [le_div_iff₀ (by positivity)]
  unfold charge
  rw [Law.sum, sum_mul]
  simpa using sum_le_sum (s := univ) fun i _ => X_mean x g hx hp i

/-- Moving y balls onto a bin of load a, with a tangent at z to the logarithm. -/
lemma land_tangent {a y z : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hz : 0 < z) :
    f (a + y) - f a ≤ y * log z + y * ((a + y) / z) := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h1 := log_le_sub_one_of_pos (show 0 < (a+y)/z by positivity)
  rw [log_div (by positivity) hz.ne'] at h1
  have h2 : a * log (a+y) ≤ f a + y := by
    have := tangent ha (show 0 < a+y by positivity)
    linarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h1 hy.le
  unfold f at *
  linarith only [h2, h3]

lemma log_nineteen : log 0.19 ≤ -1.6579 := by
  have h0 := log_le_log (show (0 : ℝ) < 0.19^28 by norm_num)
    (show (0.19 : ℝ)^28 ≤ (1/2)^67 by norm_num)
  rw [log_pow, log_pow, one_div, log_inv] at h0
  push_cast at h0
  linarith only [h0, log_two_gt_d9]

/-- With at least eight groups the constant need not grow with d. -/
lemma wide_round {p : Law (Targets d s)} {hs : 0 < s} (x : Loads s) {k : ℕ}
    (g : Groups d k) (hx : (∑ i, x i) + k = n) (hsn : s ≤ n) (hp : Draw d hs p)
    (hd : 8 ≤ d) :
    p.E (fun I => F (land x g I)) + k ≤ F x + f k + 10.6 * n / s := by
  have hs' : (0 : ℝ) < s := by positivity
  let M : ℝ := (n : ℝ) / s
  have hM : 1 ≤ M := (one_le_div hs').mpr (by exact_mod_cast hsn)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hg (i) : g.size i = 0 := by
      have := (single_le_sum (f := g.size) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans g.total.le
      omega
    have hl (I : Targets d s) : land x g I = x := by
      funext j
      simp [land, landOn, hg]
    simp only [hl, Law.const]
    simp only [Nat.cast_zero, f, zero_mul, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hk' : (0 : ℝ) < k := by positivity
  let y := fun i : Fin d => (g.size i : ℝ)
  have hy (i) : 0 ≤ y i := Nat.cast_nonneg _
  let z := fun i : Fin d => y i + M
  have hz (i) : 0 < z i := by have := hy i; unfold z; linarith
  have hy8 (i) : y i ≤ k / 8 + 1 := by
    have h1 := sum_le_sum (s := univ) fun j _ => g.even i j
    rw [sum_add_distrib, g.total] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    have h2 : 8 * (g.size i) ≤ k + 8 := by
      by_contra! hb
      have : d * (g.size i - 1) ≤ k := by rw [Nat.mul_sub_one]; omega
      have := Nat.mul_le_mul_right (g.size i - 1) hd
      omega
    have h3 : 8 * (g.size i : ℝ) ≤ k + 8 := by exact_mod_cast h2
    unfold y
    linarith only [h3]
  have hlog (i) : log (z i) ≤ log k + (z i / (0.19 * k) - 1 + log 0.19) := by
    have h1 := log_le_sub_one_of_pos (show 0 < z i / (0.19 * k) from div_pos (hz i) (by positivity))
    rw [log_div (hz i).ne' (by positivity), log_mul (by norm_num) hk'.ne'] at h1
    linarith only [h1]
  have hone (i) : log (z i) + 1 ≤ log k - 1 + 10.6 * M / k := by
    have h1 : z i / (0.19 * k) ≤ (k / 8 + 2 * M) / (0.19 * k) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      unfold z
      linarith only [hy8 i, hM]
    have h2 : (k / 8 + 2 * M) / (0.19 * k) = 1/1.52 + (2/0.19) * (M / k) := by
      field_simp
      ring
    have h3 : 0 ≤ M / k := by positivity
    rw [mul_div_assoc]
    norm_num at h2
    linarith only [hlog i, h1, h2, h3, log_nineteen]
  have hstep (I : Targets d s) : F (land x g I) ≤
      F x + ∑ i, (y i * log (z i) + y i / z i * (X x g I i + y i)) := by
    have h1 := increments x g I f
    have h2 := sum_le_sum (s := univ) fun i _ =>
      land_tangent (show 0 ≤ X x g I i from Nat.cast_nonneg _) (hy i) (hz i)
    unfold F
    have h3 : ∑ i, (y i * log (z i) + y i / z i * (X x g I i + y i)) =
        ∑ i, (y i * log (z i) + y i * ((X x g I i + y i) / z i)) :=
      sum_congr rfl fun i _ => by ring
    rw [h3]
    linarith only [h1, h2]
  have hE := p.mono hstep
  rw [Law.add, Law.const, Law.sum] at hE
  have hi (i) : p.E (fun I => y i * log (z i) + y i / z i * (X x g I i + y i)) ≤
      y i * (log k - 1 + 10.6 * M / k) := by
    rw [Law.add, Law.const, Law.scale, Law.add, Law.const]
    have h1 : p.E (fun I => X x g I i) + y i ≤ z i := by
      have := (le_div_iff₀ hs').mpr (X_mean x g hx hp i)
      unfold z M
      linarith only [this]
    have h2 : y i / z i * (p.E (fun I => X x g I i) + y i) ≤ y i := by
      refine (mul_le_mul_of_nonneg_left h1 (div_nonneg (hy i) (hz i).le)).trans_eq ?_
      exact div_mul_cancel₀ _ (hz i).ne'
    linarith only [h2, mul_le_mul_of_nonneg_left (hone i) (hy i)]
  have hsum := sum_le_sum (s := univ) fun i _ => hi i
  rw [← sum_mul, show ∑ i, y i = k from g.mass] at hsum
  have he : (k : ℝ) * (log k - 1 + 10.6 * M / k) = f k - k + 10.6 * n / s := by
    unfold f M
    field_simp
  rw [he] at hsum
  linarith only [hE, hsum]

/-- One deletion in the mean, for every number of groups. -/
lemma round_mean {p : Law (Targets d s)} {hs : 0 < s} (x : Loads s) {k : ℕ}
    (g : Groups d k) (hx : (∑ i, x i) + k = n) (hsn : s ≤ n) (hp : Draw d hs p)
    (hd : 2 ≤ d) :
    p.E (fun I => F (land x g I)) + h * k ≤ F x + f k + (c + kap d * n / s) := by
  have h1 : p.E (fun I => F (land x g I)) + h * k ≤ F x + f k + (c + L * d * n / s) := by
    have ha := p.mono (fun I => show F (land x g I) ≤
        (F x + f k - h * k + c) + L * charge x g I by
      linarith only [deterministic_charge x g I hd])
    rw [Law.add, Law.const, Law.scale] at ha
    have hb := mul_le_mul_of_nonneg_left (charge_mean x g hx hp) L_pos.le
    have hq : L * ((d : ℝ) * n / s) = L * d * n / s := by ring
    linarith only [ha, hb, hq]
  rcases le_total (L * d) 10.6 with hc | hc
  · rwa [kap, min_eq_left hc]
  rw [kap, min_eq_right hc]
  have hd8 : 8 ≤ d := by
    by_contra! hb
    have h7 : (d : ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
    have hL : L = 2 * log 2 := by
      rw [show L = log ((2 : ℝ)^2) by norm_num [L], log_pow]
      norm_num
    rw [hL] at hc
    nlinarith only [hc, h7, log_two_lt_d9, log_two_gt_d9]
  have h2 := wide_round x g hx hsn hp hd8
  have h3 : h ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)
    unfold h
    linarith only [this]
  have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h2, h4, c_pos]

theorem level_valid (hn : 0 < n) (hd : 2 ≤ d) (r : ℕ) : DuringPlay n d (level n d r) := by
  intro s hs p x hsn hx b g hp m
  have hL := kap_nonneg d
  have hc : ((s : ℝ) + 1) = ((s + 1 : ℕ) : ℝ) := by push_cast; rfl
  unfold level
  rw [hc]
  simp only [Nat.floor_natCast, undo_scale hn hd]
  by_cases hr : r ≤ s
  · simp only [ite_eq_left hr, ite_eq_left (show r ≤ s + 1 by omega)]
    obtain ⟨hm, hf, _⟩ := remove_bin x b
    have ha : allow n d r (s+1) = allow n d r s + (c + kap d * n / s) := by
      unfold allow
      exact sum_Ico_succ_top hr _
    have he (I : Targets d s) :
        F (land (survivors x b) g I) + h * ((m + x b : ℕ) : ℝ) + allow n d r s =
        (h * m + h * x b + allow n d r s) + F (land (survivors x b) g I) := by
      push_cast
      ring
    simp only [he, Law.add, Law.const]
    rw [ha]
    linarith only [round_mean (survivors x b) g (by rw [add_comm, hm, hx]) (by omega) hp hd, hf]
  · simp only [ite_eq_right hr, Law.const]
    split
    · refine add_nonneg (add_nonneg (F_nonneg x) (mul_nonneg h_pos.le (Nat.cast_nonneg m))) ?_
      refine sum_nonneg fun i _ => add_nonneg c_pos.le ?_
      positivity
    · exact le_rfl

/-- From any position, with every ball placed. -/
theorem Play.mean_from (hp : Play n d 0 x m P) (hd : 2 ≤ d) (hn : 0 < n) (hs : s ≤ n)
    (hx : ∑ i, x i = n) (hrs : r ≤ s) :
    h * P.E (fun R => R r) ≤ F x + h * m + allow n d r s := by
  have hpay {t : ℕ} (u : Loads t) (a : ℕ) (ht : r ≤ t) :
      h * a ≤ level n d r t (D n d u a) (V n u) := by
    unfold level
    rw [Nat.floor_natCast, ite_eq_left ht, undo_scale hn hd]
    have := kap_nonneg d
    have : 0 ≤ allow n d r t := sum_nonneg fun i _ => add_nonneg c_pos.le (by positivity)
    linarith only [F_nonneg u, this]
  have hb := hp.bound (H := level n d r) hd hn hs (by simpa using hx)
    (Or.inr ⟨rfl, level_valid hn hd r⟩) (fun t R => if r ≤ t then h * R r else 0)
    (by
      intro u a
      split
      · rename_i ht
        simpa using hpay u a ht
      · rename_i ht
        simp [level, ht])
    (by
      intro t _ _ u a
      by_cases he : r = t+1
      · left
        intro R
        have hq := hpay u a he.le
        push_cast at hq
        simpa [record, he] using hq
      right
      intro R
      simp [record, he, show r ≤ t+1 ↔ r ≤ t by omega])
  simp only [ite_eq_left hrs, Law.scale] at hb
  refine hb.trans_eq ?_
  unfold level
  rw [Nat.cast_zero, add_zero, Nat.floor_natCast, ite_eq_left hrs, undo_scale hn hd]

/-- Sums of 1/i against logarithms. -/
lemma sum_inv (hr : 1 ≤ r) (hn : r ≤ n) :
    ∑ i ∈ Ico r n, (1 : ℝ)/i ≤ 1/r - 1/n + log ((n : ℝ)/r) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : (r : ℝ) ≠ 0 := by positivity
    simp [div_self this]
  | succ n hn ih =>
    have hr' : (0 : ℝ) < r := by positivity
    have ht : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [sum_Ico_succ_top hn]
    have h1 := log_le_sub_one_of_pos (show 0 < (n : ℝ)/(n+1) by positivity)
    rw [log_div ht.ne' (by positivity)] at h1
    have h2 : (n : ℝ)/(n+1) + 1/(n+1) = 1 := by field_simp
    push_cast
    rw [log_div (by positivity) hr'.ne'] at ih ⊢
    linarith only [h1,h2,ih]

lemma allow_le (hr : 1 ≤ r) (hrn : r ≤ n) :
    allow n d r n ≤ c * n + kap d * n * (1 + log ((n : ℝ)/r)) := by
  have hL := kap_nonneg d
  have he : allow n d r n = c * ((n : ℝ)-r) + kap d * n * ∑ i ∈ Ico r n, (1 : ℝ)/i := by
    unfold allow
    rw [sum_add_distrib, mul_sum]
    simp only [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div, Nat.cast_sub hrn]
    ring
  have h1 : (1 : ℝ)/r ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
  have h2 : (0 : ℝ) ≤ 1/n := by positivity
  have hs : ∑ i ∈ Ico r n, (1 : ℝ)/i ≤ 1 + log ((n : ℝ)/r) := by
    linarith only [sum_inv hr hrn, h1, h2]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ kap d * n by positivity),
    mul_nonneg c_pos.le (Nat.cast_nonneg (α := ℝ) r)]

/-- Twice the number of pairs of balls that share a bin. -/
def pairs (x : Loads s) : ℝ := ∑ i, (x i : ℝ) * (x i - 1)

lemma F_le_pairs (x : Loads s) : F x ≤ pairs x := by
  refine sum_le_sum fun i _ => ?_
  unfold f
  rcases (Nat.cast_nonneg (α := ℝ) (x i)).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h0) h0.le

/-- With j balls still to be placed at random. -/
theorem Play.mean_start (hp : Play n d j x m P) (hd : 2 ≤ d) (hn : 0 < n) (hs : s ≤ n)
    (hx : (∑ i, x i) + j = n) (hrs : r ≤ s) :
    h * P.E (fun R => R r) ≤ pairs x + h * m +
      ((n : ℝ) * (n-1) - ((n : ℝ)-j) * ((n : ℝ)-j-1)) / n + allow n d r s := by
  induction hp with
  | finish x m =>
    have h0 := (Play.finish (n := n) (d := d) x m).mean_from hd hn hs (by simpa using hx) hrs
    simp only [Nat.cast_zero, sub_zero, sub_self, zero_div, add_zero]
    linarith only [h0, F_le_pairs x]
  | delete x m b g hp next children _ =>
    have h0 := (Play.delete x m b g hp next children).mean_from hd hn hs (by simpa using hx) hrs
    simp only [Nat.cast_zero, sub_zero, sub_self, zero_div, add_zero]
    linarith only [h0, F_le_pairs x]
  | @place inst j x next _ ih =>
    have hn' : (0 : ℝ) < n := by positivity
    change h * (Law.uniform (Fin n)).E (fun i => (next i).E (fun R => R r)) ≤ _
    rw [← Law.scale]
    have hq (i : Fin n) : pairs (put x i) = pairs x + 2 * x i := by
      have := put_change x i (fun z => z * (z-1))
      unfold pairs
      linarith only [this]
    have hE : (Law.uniform (Fin n)).E (fun i => (x i : ℝ)) = ((n : ℝ) - (j+1)) / n := by
      change (∑ i, (x i : ℝ)) / (Fintype.card (Fin n) : ℝ) = _
      rw [Fintype.card_fin]
      congr 1
      have : ((∑ i, x i : ℕ) : ℝ) + ((j+1 : ℕ) : ℝ) = n := by exact_mod_cast hx
      push_cast at this
      linarith only [this]
    refine ((Law.uniform (Fin n)).mono fun i =>
      ih i le_rfl (by rw [put_mass]; omega) hrs).trans ?_
    simp only [hq, Law.add, Law.const, Law.scale, hE]
    push_cast
    apply le_of_eq
    field_simp
    ring
  | mix p next _ ih =>
    change h * p.E (fun i => (next i).E (fun R => R r)) ≤ _
    rw [← Law.scale]
    exact p.bound fun i => ih i hs hx hrs

end
end Bins
