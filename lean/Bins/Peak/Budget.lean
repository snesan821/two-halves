import Bins.Peak.Crossing
import Bins.Peak.Split

namespace Bins.Peak
noncomputable section
open Real Finset
variable {s r n d k : ℕ} {a v R S I W A Y : ℝ}

def clock (R I W : ℝ) (s : ℕ) := s * I + W * (1 - R/s)

lemma clock_nn (hr : 0 < R) (hI : 0 ≤ I) (hw : 0 ≤ W) (hs : R ≤ s) :
    0 ≤ clock R I W s := add_nonneg (by positivity)
  (mul_nonneg hw (sub_nonneg.mpr ((div_le_one (hr.trans_le hs)).mpr hs)))

lemma clock_pay (hr : 0 < R) (hw : 0 ≤ W) (hs : R ≤ s)
    (h : Y ≤ A + I + W / 2 * (R / (s : ℝ)^2)) :
    Y + clock R I W s ≤ A + clock R I W (s+1) := by
  have hs' : 0 < (s:ℝ) := hr.trans_le hs
  have h1 : 1 ≤ (s:ℝ) := by
    exact_mod_cast (show 1 ≤ s by exact_mod_cast hs')
  have h2 : W / 2 * (R / (s : ℝ)^2) ≤ W * (R/s - R/(s+1)) := by
    rw [div_sub_div _ _ hs'.ne' (by positivity)]
    field_simp
    nlinarith only [mul_nonneg hw (sub_nonneg.mpr h1)]
  unfold clock
  rw [Nat.cast_succ]
  linarith only [h,h2]

lemma clock_cap (hr : 0 < R) (hw : 0 ≤ W) : clock R I W n ≤ n*I + W := by
  unfold clock
  exact add_le_add le_rfl (mul_le_of_le_one_right hw (sub_le_self _ (by positivity)))

lemma cost_double (ha : 0 ≤ a) (he : exp a ≤ 21/20) (hd : 2 ≤ d) (g : Groups d k) :
    cost (2*a) g ≤ 21/10 * cost a g + 41/10 * loss a g := by
  have h (i : Fin d) : u (2*a) (g.size i) = 2*u a (g.size i) + u a (g.size i)^2 := by
    unfold u
    rw [mul_assoc, two_mul, exp_add]
    ring
  have h1 := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => h i)
  rw [sum_add_distrib, ← mul_sum] at h1
  have h2 : ∑ i, u a (g.size i)^2 ≤ cost a g ^ 2 := by
    rw [sq, cost, pool, sum_mul]
    apply sum_le_sum
    intro i _
    rw [sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => u a (g.size j))
      (fun _ _ => u_nn ha (by positivity)) (mem_univ i)) (u_nn ha (by positivity))
  change cost (2*a) g = 2 * cost a g + _ at h1
  have h3 : u a 1 ≤ 1/10 := by simp only [u,mul_one]; linarith
  have h4 : 0 ≤ cost a g := pool_nn ha g.size
  linarith only [h1,h2,cost_sq ha hd g, mul_le_mul_of_nonneg_right h3 h4,
    mul_le_mul_of_nonneg_right he (loss_nn ha g)]

lemma double_pay (ha : 0 ≤ a) (he : exp a ≤ 21/20) (hd : 2 ≤ d)
    (hr : 0 < R) (hs : R ≤ s) (g : Groups d k) :
    cost (2*a) g / s + clock R (3*(u a 1/R)) (11/20) s ≤
      22 / R * loss a g + clock R (3*(u a 1/R)) (11/20) (s+1) := by
  apply clock_pay hr (by norm_num) hs
  have h0 := loss_nn ha g
  have h1 := price ha hd g hr hs (by norm_num : (0:ℝ) < 2)
  have h2 := div_le_div_of_nonneg_right (cost_double ha he hd g) (Nat.cast_nonneg (α := ℝ) s)
  rw [add_div, mul_div_assoc, mul_div_assoc] at h2
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [h1,h2, div_le_div_of_nonneg_left h0 hr hs, div_nonneg (u_nn ha zero_le_one) hr.le,
    mul_le_mul_of_nonneg_right he (div_nonneg h0 hr.le),
    div_nonneg h0 hr.le, div_nonneg hr.le (sq_nonneg (s:ℝ))]

lemma small_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/128) : exp x ≤ 21/20 := by
  refine (exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-x)]
  linarith

lemma exp_five : exp (5/4) ≤ 4 := by
  have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
  rw [show (5:ℝ)/4 = (↑(10 : ℕ) : ℝ)*(1/8) by norm_num, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le h 10).trans (by norm_num)

def seed (n r : ℕ) := (r : ℝ) / n / 256

lemma seed_info (hr : 0 < r) (hn : r ≤ n) :
    let a := seed n r
    0 < a ∧ exp a ≤ 21/20 ∧ n * u a 1 ≤ r / 240 ∧ n * u (2*a) 1 ≤ r / 120 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hr.trans_le hn
  let a := seed n r
  have ha : 0 < a := by unfold a seed; positivity
  have h1 : a ≤ 1/256 := div_le_div_of_nonneg_right
    ((div_le_one hn').mpr (by exact_mod_cast hn)) (by norm_num)
  have h2 : n * a = r / 256 := by unfold a seed; field_simp
  have hu (b : ℝ) (hb : 0 ≤ b) (hb' : b ≤ 1/128) : u b 1 ≤ b * (21/20) := by
    simpa using (u_upper (z := b) 1).trans (mul_le_mul_of_nonneg_left
      (show exp (b*1) ≤ 21/20 by simpa using small_exp hb hb') (by positivity))
  refine ⟨ha, small_exp ha.le (by linarith), ?_, ?_⟩
  · linarith only [h2, mul_le_mul_of_nonneg_left (hu a ha.le (by linarith)) hn'.le,
      Nat.cast_nonneg (α := ℝ) r]
  linarith only [h2, mul_le_mul_of_nonneg_left (hu (2*a) (by positivity) (by linarith)) hn'.le,
    Nat.cast_nonneg (α := ℝ) r]

end
end Bins.Peak
