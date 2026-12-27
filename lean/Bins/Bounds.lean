import Bins.Game

namespace Bins
noncomputable section
open Real Finset

variable {n d s j m : ℕ} {P : Law Trace} {x : Loads s}

abbrev scale (n d : ℕ) : ℝ := 4 * L * d * n

lemma scale_pos (hn : 0 < n) (hd : 2 ≤ d) : 0 < scale n d := by
  have := L_pos
  have : 0 < d := by omega
  unfold scale
  positivity

lemma moves_le (x : Loads s) (m : ℕ) : h * m / scale n d ≤ D n d x m := by
  have := L_pos
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (F_nonneg _)) (by positivity)

lemma quad_fair (B : ℝ) : Fair (fun t a v => W B t a v + 288*t) := by
  intro α p t a v a' v' hs hv
  rw [Law.add, Law.const]
  linarith only [hs.quadratic B hv]

/-- Paying 288 per step for the quadratic process. A hit costs (2n)^2. -/
theorem Play.simultaneous (hp : Play n d j x 0 P) (hd : 2 ≤ d)
    (hn : 0 < n) (hs : s ≤ n) (hx : (∑ i, x i) + j = n)
    (ht : (s : ℝ) + j ≤ 2 * n) (hf : F x = 0) (hv : V n x ≤ 1 / n) :
    prob P (Ever (fun r u => scale n d * (log 2 + 13 * log (2 * (n : ℝ)/r)) < h * u) s)
      ≤ 152 / n := by
  let B := 12 * log (2 * n)
  have hn' : (0 : ℝ) < n := by positivity
  have hit {r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (u : Loads r) (l : ℕ)
      (hh : scale n d * (log 2 + 13 * log (2 * (n : ℝ)/r)) < h * l) :
      (2 * (n : ℝ))^2 ≤ W B r (D n d u l) (V n u) + 288 * r := by
    have hr' : (0 : ℝ) < r := by positivity
    rw [mul_comm, ← lt_div_iff₀ (scale_pos hn hd)] at hh
    have hrn : (r : ℝ) ≤ 2 * n := by exact_mod_cast (show r ≤ 2 * n by omega)
    have hz : log 2 + log (2 * (n : ℝ) / r) ≤ Z B r (D n d u l) := by
      rw [log_div (by positivity) hr'.ne'] at hh ⊢
      unfold Z B
      linarith only [hh, moves_le (n := n) (d := d) u l]
    have he := exp_le_exp.mpr hz
    rw [exp_add, exp_log (by norm_num), exp_log (by positivity)] at he
    have hu : 2 * (n : ℝ)/r ≤ excess B r (D n d u l) := by
      apply le_max_of_le_left
      linarith only [he, (one_le_div hr').mpr hrn]
    have hm := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hr').mp hu) 2
    unfold W
    linarith only [hm, mul_nonneg (sq_nonneg (r : ℝ)) (V_nonneg (n := n) u), hr']
  have hc := hp.crossing (H := fun t a v => W B t a v + 288*t) (K := (2 * (n : ℝ))^2)
    hd hn hs hx (Or.inl (quad_fair B))
    (fun _ _ _ h hv => add_nonneg (W_nonneg _ _ _ hv) (by positivity))
    (fun r u => scale n d * (log 2 + 13 * log (2 * (n : ℝ)/r)) < h * u) (fun hr => hit hr)
  have ht0 : 0 < (s : ℝ) + j := by
    by_contra! h
    have h1 : s = 0 := by exact_mod_cast (show (s : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) j])
    subst s
    simp at hx
    simp [hx, hn'.not_ge] at h
  have hz : Z B ((s : ℝ) + j) (D n d x 0) ≤ 0 := by
    simp only [Z, D, hf, Nat.cast_zero, mul_zero, add_zero, zero_div, zero_add, B]
    linarith only [log_le_log ht0 ht]
  have he : excess B ((s : ℝ) + j) (D n d x 0) = 0 :=
    max_eq_right (sub_nonpos.mpr (exp_le_one_iff.mpr hz))
  unfold W at hc
  rw [he, zero_pow (by decide : 2 ≠ 0), zero_add] at hc
  have hv' := mul_le_mul (pow_le_pow_left₀ ht0.le ht 2) hv (V_nonneg x) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 * (n : ℝ))^2)
  have hu : (2 * (n : ℝ))^2 * (1/n : ℝ) = 4*n := by field_simp; ring
  have hw : (2 * (n : ℝ))^2 * (152/n : ℝ) = 608*n := by field_simp; ring
  rw [hu] at hv'
  rw [hw]
  linarith only [hc, hv', ht]

end
end Bins
