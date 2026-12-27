import Bins.Peak.Ramp

namespace Bins.Peak
noncomputable section
open Real
open scoped Classical

variable {n d r i : ℕ} {P : Law Book}

def good (n r : ℕ) (w : Book) := w.fund r (seed n r) ≤ (r:ℝ)/40

lemma Start.iterate (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n)
    (hi : i ≤ rounds d r) :
    let j := rounds d r
    prob P (fun w => good n r w ∧ ceilingAt d i*r < w.fund r (ramp n r d j i)) ≤
      i * exp (-(2*j*(d:ℝ))) := by
  let j := rounds d r
  induction i with
  | zero =>
    dsimp only
    rw [Nat.cast_zero,zero_mul]
    apply P.bound
    intro w
    split
    · rename_i ht
      have hg := ht.1
      have hh := ht.2
      simp only [ramp,pow_zero,Nat.cast_zero,zero_mul,sub_zero,mul_one] at hh
      unfold good at hg
      linarith only [hh,hg,mul_le_mul_of_nonneg_right (ceiling_min hd 0).1
        (Nat.cast_nonneg (α := ℝ) r),Nat.cast_nonneg (α := ℝ) r]
    exact le_rfl
  | succ i ih =>
    have hj : i < j := hi
    obtain ⟨hl,hla,hav⟩ := ramp_step hd hr hn hj
    obtain ⟨he,hu⟩ := ramp_budget hd hr hn hj.le hl.le
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hc := ceiling_min hd i
    have hb := h.amplify hd hr hn hc.1 hc.2 hl.le
      (le_mul_of_one_le_left hl.le hd') le_rfl he hu
      (hl.trans hla).le hla hav (gap_pos j).le (gap_small j) (round_cost hd (by omega : 0 < j))
    dsimp only
    rw [Nat.cast_succ, add_mul, one_mul]
    refine le_trans (either_event ?_) (add_le_add (ih hj.le) hb)
    intro w hw
    by_cases hx : ceilingAt d i*r < w.fund r (ramp n r d j i)
    · exact Or.inl ⟨hw.1,hx⟩
    exact Or.inr ⟨le_of_not_gt hx, lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ceiling_step hd i)) (by positivity)) hw.2⟩

theorem Start.raised (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    let j := rounds d r
    prob P (fun w => good n r w ∧ (r:ℝ)^2 < w.fund r (ramp n r d j j)) ≤ 1/(d:ℝ)^j := by
  intro j
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  by_cases hz : j = 0
  · rw [hz,pow_zero,div_one]
    exact P.bound fun w => by split <;> norm_num
  have hc : ceilingAt d j ≤ r := by
    unfold ceilingAt
    rw [← le_log_iff_exp_le (by positivity)]
    have hl := room (show 0 < rounds d r from Nat.pos_of_ne_zero hz)
    change level d j ≤ _ at hl
    linarith [log_nonneg hr']
  refine (sub_event ?_).trans ((h.iterate hd hr hn le_rfl).trans (cost_small hd _))
  exact fun w hw => ⟨hw.1, lt_of_le_of_lt (by rw [sq]; gcongr) hw.2⟩

def limit (n d r : ℕ) := 1024 * ((n:ℝ)/r) * (1 + log r) / (d:ℝ)^(rounds d r)

lemma raised_load (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) (w : Book)
    (hw : ∀ a, 0 ≤ a → u a (w.peak r) ≤ w.fund r a)
    (hs : w.fund r (ramp n r d (rounds d r) (rounds d r)) ≤ (r:ℝ)^2) :
    (w.peak r:ℝ) ≤ limit n d r := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  let j := rounds d r
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hn
  have ha : 0 < seed n r := (seed_info hr hn).1
  have ht : 0 < ramp n r d j j := mul_pos (by positivity)
    (lt_trans (by norm_num) (ramp_factor (le_refl j)).1)
  have h1 : log (1+(r:ℝ)^2) ≤ 2*(1+log r) := by
    have h2 := log_le_log (by positivity : 0 < 1+(r:ℝ)^2)
      (show 1+(r:ℝ)^2 ≤ 2*(r:ℝ)^2 by nlinarith)
    rw [log_mul (by norm_num) (by positivity),log_pow] at h2
    push_cast at h2
    linarith only [h2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  refine (read_peak ht (hw _ ht.le) hs).trans ?_
  rw [div_le_iff₀ ht]
  have h2 : 0 ≤ limit n d r := by unfold limit; have := log_nonneg hr'; positivity
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ramp_factor (le_refl j)).1.le
      (show 0 ≤ seed n r * (d:ℝ)^j by positivity)) h2))
  unfold limit seed j
  exact le_of_eq (by field_simp; ring)

theorem Start.refined (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    prob P (fun w => good n r w ∧ limit n d r < w.peak r) ≤ 1/(d:ℝ)^(rounds d r) := by
  refine le_trans (h.sub_safe hr hn ?_) (h.raised hd hr hn)
  intro w hw ht
  exact ⟨ht.1,lt_of_not_ge fun hs => ht.2.not_ge (raised_load hd hr hn w hw hs)⟩

end
end Bins.Peak
