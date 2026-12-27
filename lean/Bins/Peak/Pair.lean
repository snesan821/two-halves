import Bins.Peak.Split

namespace Bins.Peak
noncomputable section
open Real Finset
variable {k : ℕ} {a : ℝ}

lemma pair_gap (ha : 0 ≤ a) (he : u a 1 ≤ 89/1000) {x y : ℕ} (h : x ≤ y+1) :
    (u a x - u a y) * |u a x - u a y| ≤ (2/125)*(1+u a x*u a y) := by
  have hx := u_nn ha (Nat.cast_nonneg x)
  have hy := u_nn ha (Nat.cast_nonneg y)
  rcases le_total (u a x) (u a y) with hl | hl
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (abs_nonneg _)).trans (by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hl), ← sq]
  have h1 := u_inc ha (show (x:ℝ) ≤ y+(1:ℝ) by exact_mod_cast h)
  rw [u_add] at h1
  have h2 : u a x - u a y ≤ 89/1000*(1+u a y) := by
    linarith only [h1, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1+u a y)]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr hl) h2 2).trans ?_
  linarith only [sq_nonneg (1-u a y),mul_le_mul_of_nonneg_right hl hy,
    sq_nonneg (u a y)]

lemma pair_bounds (ha : 0 ≤ a) (he : u a 1 ≤ 89/1000) (g : Groups 2 k) :
    cost a g ^ 2 ≤ 502/125 * loss a g + 2/125 ∧
    cost (2*a) g ≤ 2*cost a g + 252/125 * loss a g + 2/125 := by
  let x := g.size 0
  let y := g.size 1
  have hm : (x:ℝ)+y = k := by simpa [Fin.sum_univ_two] using g.mass
  have c (b : ℝ) : cost b g = u b x + u b y := Fin.sum_univ_two (fun i => u b (g.size i))
  have l : loss a g = u a x * u a y := by rw [loss,c,← hm,u_add]; ring
  have h (i : ℕ) : u (2*a) i = 2*u a i + u a i ^ 2 := by
    unfold u
    rw [mul_assoc, two_mul, exp_add]
    ring
  have gap : (u a x - u a y)^2 ≤ (2/125)*(1+u a x*u a y) := by
    rcases le_total (u a x) (u a y) with h1 | h1
    · have hh := pair_gap ha he (show y ≤ x+1 from g.even _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hh
      linarith only [hh]
    have hh := pair_gap ha he (show x ≤ y+1 from g.even _ _)
    rwa [abs_of_nonneg (sub_nonneg.mpr h1),← sq] at hh
  rw [c,l,c,h,h]
  constructor <;> linarith only [gap]

lemma pair_price (ha : 0 ≤ a) (he : u a 1 ≤ 89/1000) (g : Groups 2 k)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    let F := 4*loss a g + 227/100*z^2 + 13/500
    3*cost a g*z ≤ F ∧ cost (2*a) g*z ≤ F := by
  obtain ⟨h1,h2⟩ := pair_bounds ha he g
  have h3 := loss_nn ha g
  have h4 := mul_le_mul_of_nonneg_right hz' h3
  dsimp only
  constructor
  · linarith only [h1,sq_nonneg (cost a g - 753/500*z),sq_nonneg z]
  linarith only [mul_le_mul_of_nonneg_right h2 hz,h4,h3,hz',h1,
    sq_nonneg (cost a g - 100/49*z),sq_nonneg z]

end
end Bins.Peak
