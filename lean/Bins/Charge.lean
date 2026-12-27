import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin

/-!
# What one deletion costs

For f(x) = x log x, splitting a load k evenly lowers the sum of f by at least
c * (k - 1), and putting a group on a bin of load x raises it by at most
x * L plus log (4/3) per moved ball. The difference h = c - log (4/3) is gained
for every moved ball.
-/
namespace Bins
noncomputable section
open Real Finset
noncomputable def f (x : ℝ) := x * log x

lemma tangent {t z : ℝ} (ht : 0 ≤ t) (hz : 0 < z) :
    t * log z ≤ f t + z - t := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp [f, hz.le]
  have q := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hz h)) h.le
  rw [Real.log_div hz.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at q
  unfold f
  linarith

theorem merge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    f (x+y) ≤ f x + f y + x * log 4 + y * log (4/3) := by
  by_cases h : x+y = 0
  · have h1 : x = 0 := by linarith
    have h2 : y = 0 := by linarith
    simp [h1, h2, f]
  have hpos : 0 < x+y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm h)
  have a := tangent hx (show 0 < (x+y)/4 by positivity)
  have b := tangent hy (show 0 < (x+y)/(4/3) by positivity)
  rw [Real.log_div h (by norm_num)] at a b
  unfold f at *
  linarith

abbrev c := log 2
abbrev h := log (3/2)
abbrev L := log 4

lemma h_pos : 0 < h := log_pos (by norm_num)
lemma c_pos : 0 < c := log_pos (by norm_num)
lemma L_pos : 0 < L := log_pos (by norm_num)
lemma h_eq : h = c - log (4/3) := by
  unfold h c
  rw [← log_div (by norm_num) (by norm_num)]
  norm_num

variable {s d k n : ℕ}

/-- All orderings of the evenly rounded split, including empty groups. -/
structure Groups (d k : ℕ) where
  size : Fin d → ℕ
  total : ∑ i, size i = k
  even : ∀ i j, size i ≤ size j + 1

def halves (k : ℕ) : Groups 2 k where
  size i := if i = 0 then k / 2 else k - k / 2
  total := by simp [Fin.sum_univ_two]; omega
  even := by intros; split <;> split <;> omega

lemma Groups.mass (g : Groups d k) : ∑ i, (g.size i : ℝ) = k := by
  exact_mod_cast g.total

lemma Groups.small (g : Groups d k) (hd : 2 ≤ d) (i : Fin d) :
    3 * g.size i ≤ 2 * k ∨ k ≤ 1 := by
  let := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  have hjk : g.size i + g.size j ≤ k := by
    refine le_trans ?_ g.total.le
    rw [← sum_pair (f := g.size) (Ne.symm hj)]
    exact sum_le_sum_of_subset (subset_univ _)
  have := g.even i j
  omega

/-- An even split into at least two groups is as good as two halves. -/
lemma Groups.two_squares (g : Groups d k) (hd : 2 ≤ d) :
    2 * ∑ i, g.size i ^ 2 ≤ k ^ 2 + 1 := by
  classical
  by_cases hs : ∀ i, 2 * g.size i ≤ k
  · have ha := sum_le_sum (s := univ) fun i _ => Nat.mul_le_mul_right (g.size i) (hs i)
    rw [← mul_sum, g.total] at ha
    have he : ∑ i, 2 * g.size i * g.size i = 2 * ∑ i, g.size i ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [he] at ha
    nlinarith only [ha]
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  let := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  have hsum : g.size i + ∑ l ∈ univ.erase i, g.size l = k := by
    rw [add_sum_erase _ _ (mem_univ i), g.total]
  have hjr : g.size j ≤ ∑ l ∈ univ.erase i, g.size l :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hj, mem_univ j⟩)
  have he := g.even i j
  have hr : ∑ l ∈ univ.erase i, g.size l ^ 2 ≤ (∑ l ∈ univ.erase i, g.size l) ^ 2 := by
    rw [sq (∑ l ∈ univ.erase i, g.size l), sum_mul]
    refine sum_le_sum fun l hl => ?_
    rw [sq]
    exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ => Nat.zero_le _) hl)
  rw [← add_sum_erase _ _ (mem_univ i)]
  generalize ∑ l ∈ univ.erase i, g.size l = R at *
  generalize ∑ l ∈ univ.erase i, g.size l ^ 2 = Q at *
  obtain rfl : k = 2 * R + 1 := by omega
  have ha : g.size i = R + 1 := by omega
  rw [ha]
  nlinarith only [hr]

lemma Groups.loss (g : Groups d k) (hd : 2 ≤ d) :
    ∑ i, f (g.size i) + c * (k - 1 : ℝ) ≤ f k := by
  by_cases hk : k ≤ 1
  · have hz (x : ℕ) (hx : x ≤ 1) : f x = 0 := by
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> simp [f]
    have hi (i) : g.size i ≤ 1 := by
      refine le_trans ?_ hk
      refine le_trans ?_ g.total.le
      exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [sum_eq_zero (fun i _ => hz _ (hi i)), hz k hk, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos c_pos.le (sub_nonpos.mpr (by exact_mod_cast hk))
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  have hi (i) : f (g.size i) ≤
      (g.size i : ℝ) * (log k - c - 1) + 2 / k * (g.size i : ℝ) ^ 2 := by
    rcases (Nat.cast_nonneg (α := ℝ) (g.size i)).eq_or_lt with h0 | h0
    · simp [f, ← h0]
    have hl := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (show 0 < (g.size i : ℝ) / (k / 2) by positivity)) h0.le
    rw [log_div h0.ne' (by positivity), log_div hk0.ne' (by norm_num)] at hl
    have he : (g.size i : ℝ) * ((g.size i : ℝ) / (k / 2) - 1) =
        2 / k * (g.size i : ℝ) ^ 2 - g.size i := by field_simp
    rw [he] at hl
    unfold f c
    linarith only [hl]
  have ha := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, g.mass] at ha
  have hs : 2 * ∑ i, (g.size i : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 + 1 := by
    exact_mod_cast g.two_squares hd
  have hq : 2 / (k : ℝ) * ∑ i, (g.size i : ℝ) ^ 2 ≤ k + 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0]
    nlinarith only [hs, hk2]
  have hc : 1 / 2 ≤ c := by
    have hm := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [log_div (by norm_num) (by norm_num), log_one] at hm
    linarith only [hm]
  unfold f at *
  linarith only [ha, hq, hc]

lemma Groups.squares (g : Groups d k) (hd : 2 ≤ d) :
    ∑ i, (g.size i : ℝ)^2 ≤ 2/3 * (k : ℝ)^2 + 1 := by
  have hi (i) : (g.size i : ℝ) ≤ (if k ≤ 1 then 1 else 2/3 * (k : ℝ)) := by
    split
    · have hi : g.size i ≤ k := le_trans (single_le_sum
        (f := g.size) (fun _ _ => Nat.zero_le _) (mem_univ i)) g.total.le
      exact_mod_cast (show g.size i ≤ 1 by omega)
    · rename_i hk
      have hb : 3 * (g.size i : ℝ) ≤ 2 * k := by
        exact_mod_cast (g.small hd i).resolve_right hk
      linarith
  have ha := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hi i) (Nat.cast_nonneg (g.size i))
  simp only [← sq, ← sum_mul, g.mass] at ha
  split at ha
  · rename_i hk
    nlinarith [show (k : ℝ) ≤ 1 by exact_mod_cast hk]
  · linarith

end
end Bins
