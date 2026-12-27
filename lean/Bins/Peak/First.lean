import Bins.Peak.Budget

namespace Bins.Peak
noncomputable section
open Real Finset
open scoped Classical

variable {n d r : ℕ} {P : Law Book}

lemma sub_event {E F : Book → Prop} (h : ∀ w, E w → F w) : prob P E ≤ prob P F := by
  apply P.mono
  intro w
  split <;> split <;> norm_num
  exact absurd (h w (by assumption)) (by assumption)

lemma either_event {E F G : Book → Prop} (h : ∀ w, E w → F w ∨ G w) :
    prob P E ≤ prob P F + prob P G := by
  unfold prob
  rw [← Law.add]
  apply P.mono
  intro w
  split <;> split <;> split <;> norm_num
  exact absurd ((h w (by assumption)).resolve_left (by assumption)) (by assumption)

/-- Initial exponential potential. No asymptotic or unspecified constants. -/
theorem Start.seed_bound (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    prob P (fun w => (r:ℝ)/40 < w.fund r (seed n r)) ≤ 6600*d/r := by
  let a := seed n r
  let R := (r:ℝ)
  let day := clock R (3*(u a 1/R)) (11/20)
  have hR : 0 < R := by unfold R; exact_mod_cast hr
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hr.trans_le hn
  obtain ⟨ha,he,hu,hv⟩ := seed_info hr hn
  have ca : exp (5/4) * (n * u a 1 + R/512) ≤ R/40 := by
    refine (mul_le_mul_of_nonneg_right exp_five
      (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (u_nn ha.le zero_le_one))
        (show 0 ≤ R/512 by positivity))).trans ?_
    unfold R
    linarith only [hu, Nat.cast_nonneg (α := ℝ) r]
  have hav : a ≤ 2*a := by change 0 < a at ha; linarith
  let f := flatRate hav zero_le_one (twice ha.le (R/512)) (5/4)
  have ac : Account d n r a a (2*a) (R/40) (R/512) (5/4) (22/R) day f :=
    ⟨by omega,hr,ha.le,ha.le,hav,by positivity,
      by positivity,fun _ => ca.trans (le_add_of_nonneg_right (mul_nonneg ha.le (Nat.cast_nonneg _))),
      fun _ hs =>
        clock_nn hR (mul_nonneg (by norm_num) (div_nonneg (u_nn ha.le zero_le_one) hR.le))
          (by norm_num) (by unfold R; exact_mod_cast hs),
        fun hs g => ⟨_, div_le_div_of_nonneg_right (cost_mono hav g) (Nat.cast_nonneg _),
          (one_mul _).ge, double_pay ha.le he hd hR (by unfold R; exact_mod_cast hs) g⟩⟩
  have hb : 22/R*(R/40) + day n + u (2*a) 1 ≤ 5/4 := by
    have h2 : n * (3*(u a 1/R)) ≤ 3/240 := by
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hR]
      unfold a R
      linarith only [hu]
    have h3 : u (2*a) 1 ≤ 1/120 := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
      unfold a
      linarith only [hv, show (r:ℝ) ≤ n by exact_mod_cast hn]
    have h4 : 22/R*(R/40) = 22/40 := by field_simp
    unfold day
    linarith only [h4,h3,h2,clock_cap (n := n) (I := 3*(u a 1/R)) hR
      (by norm_num : (0:ℝ) ≤ 11/20)]
  have hc := h.cross ac hn (by positivity) hb
  simp only [f,flatRate,one_mul,sub_zero] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (R/512)^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (sub_event fun w hw =>
    ⟨Or.inl trivial, ca.trans_lt hw⟩) (sq_nonneg _)).trans (hc.trans ?_)
  have ht := mul_le_mul_of_nonneg_right (sub_le_sub exp_five (le_refl 1))
    (mul_nonneg (Nat.cast_nonneg n) (u_nn (show 0 ≤ 2*a from mul_nonneg
      (by norm_num) ha.le) zero_le_one))
  rw [mul_assoc (d:ℝ)]
  refine (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_left hv (by norm_num))) (Nat.cast_nonneg d)).trans ?_
  unfold R
  field_simp
  norm_num

lemma read_peak {a H : ℝ} {w : Book} (ha : 0 < a)
    (hw : u a (w.peak r) ≤ w.fund r a) (hg : w.fund r a ≤ H) :
    (w.peak r : ℝ) ≤ log (1+H) / a := by
  have h1 : exp (a * w.peak r) ≤ 1+H := by unfold u at hw; linarith
  rw [le_div_iff₀ ha, mul_comm, ← log_exp (a*w.peak r)]
  exact log_le_log (exp_pos _) h1

lemma Start.sub_safe (h : Start n d P) (hr : 0 < r) (hn : r ≤ n)
    {E F : Book → Prop} (he : ∀ w, (∀ a, 0 ≤ a → u a (w.peak r) ≤ w.fund r a) → E w → F w) :
    prob P E ≤ prob P F := by
  unfold prob
  rw [← sub_nonpos, ← Law.sub]
  apply h.safe hr hn
  intro w hw _ _ _
  split <;> split <;> norm_num
  exact absurd (he w hw (by assumption)) (by assumption)

theorem Start.log_tail (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n) :
    prob P (fun w => log (1+(r:ℝ)/40) / seed n r < w.peak r) ≤ 6600*d/r := by
  refine le_trans ?_ (h.seed_bound hd hr hn)
  apply h.sub_safe hr hn
  intro w hw hhit
  exact lt_of_not_ge fun hg => hhit.not_ge
    (read_peak (seed_info hr hn).1 (hw _ (seed_info hr hn).1.le) hg)

end
end Bins.Peak
