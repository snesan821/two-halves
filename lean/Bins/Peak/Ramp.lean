import Bins.Peak.Tower

namespace Bins.Peak
noncomputable section
open Real
variable {n r d j i : ℕ}

def gap (j : ℕ) := 1 / (2*((j:ℝ)+1))
def ramp (n r d j i : ℕ) := seed n r * (d:ℝ)^i * (1-i*gap j)

lemma gap_pos (j : ℕ) : 0 < gap j := by unfold gap; positivity

lemma gap_small (j : ℕ) : gap j ≤ 1 := by
  unfold gap
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) j]

lemma ramp_factor (hi : i ≤ j) : 1/2 < 1-(i:ℝ)*gap j ∧ 1-(i:ℝ)*gap j ≤ 1 := by
  constructor
  · unfold gap
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith only [show (i:ℝ) ≤ j by exact_mod_cast hi]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (gap_pos _).le)

lemma ramp_step (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) (hi : i < j) :
    let l := ramp n r d j i
    let a := ramp n r d j (i+1)
    0 < l ∧ l < a ∧ a + gap j * a ≤ d*l := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha := (seed_info hr hn).1
  have h0 : 0 < seed n r * (d:ℝ)^i := by positivity
  obtain ⟨h1,h2⟩ := ramp_factor hi.le
  obtain ⟨h3,h5⟩ := ramp_factor hi
  simp only [ramp, pow_succ, Nat.cast_succ] at *
  have h4 : (1-(i:ℝ)*gap j) < d * (1-((i:ℝ)+1)*gap j) := by
    linarith only [h2,h3,mul_le_mul_of_nonneg_right hd'
      (show 0 ≤ 1-((i:ℝ)+1)*gap j by linarith)]
  refine ⟨mul_pos h0 (by linarith),?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left h4 h0]
  linarith only [mul_le_mul_of_nonneg_left h5
    (show 0 ≤ seed n r * (d:ℝ)^i*d*gap j from mul_nonneg (by positivity) (gap_pos _).le)]

lemma level_pow (hd : 2 ≤ d) (i : ℕ) : (d:ℝ)^(i+1) ≤ level d i / 16 := by
  induction i with
  | zero => rw [zero_add,pow_one]; linarith [level_min d 0,Nat.cast_nonneg (α := ℝ) d]
  | succ i ih =>
    have ⟨hc,hdc⟩ := ceiling_min hd i
    have h1 : (d:ℝ)^(i+1) ≤ ceilingAt d i := ih.trans (by
      unfold ceilingAt
      linarith only [add_one_le_exp (level d i/16)])
    rw [pow_succ]
    exact (mul_le_mul h1 hdc (by positivity) (exp_pos _).le).trans (by
      rw [← sq]
      exact (pow_le_pow_right₀ (by linarith) (show 2 ≤ 9 by decide)).trans (ceiling_step hd i))

lemma ramp_budget (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) (hi : i ≤ j)
    (hl : 0 ≤ ramp n r d j i) :
    let v := d * ramp n r d j i
    exp v ≤ ceilingAt d i ∧ n*u v 1 ≤ ceilingAt d i ^ 2 * r := by
  intro v
  have hr' : 0 < (r:ℝ) := by positivity
  have hn' : (r:ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) hl
  have h1 : n * seed n r = r / 256 := by
    have : 0 < (n:ℝ) := hr'.trans_le hn'
    unfold seed
    field_simp
  have h2 : n*v ≤ r * (level d i / 16) := by
    have h3 := mul_le_mul_of_nonneg_right (ramp_factor hi).2
      (show 0 ≤ (n:ℝ)*d*(seed n r*(d:ℝ)^i) from
        mul_nonneg (by positivity) (mul_nonneg (seed_info hr hn).1.le (by positivity)))
    have h4 := mul_le_mul_of_nonneg_right (show n*seed n r ≤ (r:ℝ) by linarith)
      (show 0 ≤ (d:ℝ)^(i+1) by positivity)
    have h5 := mul_le_mul_of_nonneg_left (level_pow hd i) hr'.le
    rw [pow_succ] at h4 h5
    unfold v ramp
    linarith only [h3,h4,h5]
  have h3 : exp v ≤ ceilingAt d i := by
    apply exp_le_exp.mpr
    apply le_of_mul_le_mul_left _ hr'
    exact (mul_le_mul_of_nonneg_right hn' hv).trans h2
  refine ⟨h3, ?_⟩
  have h4 : n*v ≤ r * ceilingAt d i := h2.trans (mul_le_mul_of_nonneg_left (by
    unfold ceilingAt; linarith only [add_one_le_exp (level d i/16)]) hr'.le)
  have h5 := u_upper (z := v) 1
  rw [mul_one] at h5
  linarith only [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul h4 h3 (exp_pos _).le (mul_nonneg hr'.le (exp_pos _).le)]

end
end Bins.Peak
