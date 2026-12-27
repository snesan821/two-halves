import Bins.Peak.Iterate

namespace Bins.Peak
noncomputable section
open Real
open scoped Classical
variable {n d r : ℕ} {P : Law Book}

def target (n d r : ℕ) := ((n:ℝ)/r) * (1 + log r / (d:ℝ)^(star r))
def constant (d : ℕ) := 6600*(d:ℝ) + 1280*(d:ℝ)^(offset d + 2)
def failure (d r : ℕ) := 6600*(d:ℝ)/r + 1/(d:ℝ)^(rounds d r)

theorem Start.finite_mean (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    P.E (fun w => w.peak r) ≤ 6600*d*((n:ℝ)/r) + 5/4 * limit n d r := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hn
  have hl := log_nonneg hr'
  let L := 256*((n:ℝ)/r)*(1+log r)
  let B := fun w : Book => (r:ℝ)/40 < w.fund r (seed n r)
  let F := fun w : Book => good n r w ∧ limit n d r < w.peak r
  have hl' : 0 ≤ L := by unfold L; positivity
  have hm : 0 ≤ limit n d r := by unfold limit; positivity
  have hs : log (1+(r:ℝ)/40) / seed n r ≤ L := by
    have h1 := log_le_log (by positivity : 0 < 1+(r:ℝ)/40) (show 1+(r:ℝ)/40 ≤ 2*r by linarith)
    rw [log_mul (by norm_num) (by positivity)] at h1
    rw [div_le_iff₀ (seed_info hr hn).1]
    have h2 : L*seed n r = 1+log r := by unfold L seed; field_simp
    linarith only [h1,h2,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : P.E (fun w => w.peak r) ≤ limit n d r + n * prob P B + L * prob P F := by
    unfold prob
    rw [← Law.scale, ← Law.scale, ← Law.const P (limit n d r), ← Law.add, ← Law.add,
      ← sub_nonpos, ← Law.sub]
    apply h.safe hr hn
    intro w hw _ _ hw'
    apply sub_nonpos.mpr
    have ht : (w.peak r:ℝ) ≤ n := by exact_mod_cast hw'
    by_cases hb : B w
    · rw [ite_eq_left hb,mul_one]
      split <;> linarith
    have hg : good n r w := le_of_not_gt hb
    rw [ite_eq_right hb,mul_zero,add_zero]
    by_cases hf : limit n d r < w.peak r
    · rw [ite_eq_left (show F w from ⟨hg,hf⟩),mul_one]
      exact ((read_peak (seed_info hr hn).1 (hw _ (seed_info hr hn).1.le) hg).trans hs).trans
        (le_add_of_nonneg_left hm)
    split <;> linarith
  refine h1.trans ((add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.seed_bound hd hr hn) hn'.le)) (mul_le_mul_of_nonneg_left (h.refined hd hr hn) hl')).trans ?_)
  unfold limit L
  exact le_of_eq (by ring)

lemma scale_compare (hd : 2 ≤ d) (hr : 0 < r) :
    6600*d*((n:ℝ)/r) + 5/4 * limit n d r ≤ constant d * target n d r := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hd0 : 0 < (d:ℝ) := by linarith
  have hl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  let A := (d:ℝ)^(offset d+2)
  let J := (d:ℝ)^rounds d r
  let H := (d:ℝ)^star r
  have hJ : 1 ≤ J := one_le_pow₀ hd'
  have hA : 1 ≤ A := one_le_pow₀ hd'
  have hH : 0 < H := by unfold H; positivity
  have ht : H ≤ A * J := by
    unfold H A J
    rw [← pow_add]
    exact pow_le_pow_right₀ hd' (by unfold rounds; omega)
  have h1 : (1+log r) / J ≤ A * (1 + log r / H) := by
    rw [add_div, mul_add, mul_one]
    refine add_le_add (((div_le_one (by linarith : 0 < J)).mpr hJ).trans hA) ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hH]
    linarith only [mul_le_mul_of_nonneg_left ht hl]
  have h2 : (n:ℝ)/r ≤ ((n:ℝ)/r)*(1 + log r / H) :=
    le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  change 6600*d*((n:ℝ)/r) + 5/4 * (1024 * ((n:ℝ)/r) * (1+log r) / J) ≤
    (6600*d + 1280*A) * ((n:ℝ)/r * (1 + log r/H))
  rw [mul_div_assoc (1024*_)]
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ)/r by positivity),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)]

theorem Start.upper (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    P.E (fun w => w.peak r) ≤ constant d * target n d r ∧
    prob P (fun w => constant d * target n d r < w.peak r) ≤ failure d r := by
  have ht := scale_compare (n := n) hd hr
  refine ⟨(h.finite_mean hd hr hn).trans ht,
    (either_event ?_).trans (add_le_add (h.seed_bound hd hr hn) (h.refined hd hr hn))⟩
  intro w hw
  rcases lt_or_ge ((r:ℝ)/40) (w.fund r (seed n r)) with h1 | h1
  · exact Or.inl h1
  have hl := log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast hr)
  have hm : 0 ≤ limit n d r := by unfold limit; positivity
  exact Or.inr ⟨h1,lt_of_le_of_lt (le_trans (by
    linarith only [hm,show 0 ≤ 6600*d*((n:ℝ)/r) by positivity]) ht) hw⟩

end
end Bins.Peak
