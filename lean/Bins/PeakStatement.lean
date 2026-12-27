import Bins.Peak.Limits
import Bins.Peak.Million

/-!
# The largest load that the adversary can force

Peak/History.lean plays the same game as Game.lean, but writes down more. For
every number r of bins left, a Book contains
* moves r, the number of moves so far,
* peak r, the largest load of any bin from the end of the start until then,
* finalLoad r, the largest load at that moment.
Theorem same_game says that forgetting the loads gives exactly the plays of
Game.lean. During the uniform start loads only grow, so nothing is missed.

star x is the number of natural logarithms needed to bring x down to at most
one.
-/

namespace Bins.Peak
noncomputable section
open Real Filter Topology
open scoped Classical

variable {n d r : ℕ}

theorem same_game {P : Law Trace} :
    Standard n d P ↔ ∃ Q, Start n d Q ∧ Q.map Book.moves = P := standard_iff

/-- Theorem 3(a). A first bound with explicit constants. -/
theorem first_peak {P : Law Book} (h : Start n d P) (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ≤ n) :
    prob P (fun w => 256 * ((n : ℝ)/r) * log (1 + (r : ℝ)/40) < w.peak r) ≤ 6600*d/r := by
  have hr' : (0 : ℝ) < r := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have e : 256 * ((n : ℝ)/r) * log (1 + (r : ℝ)/40) = log (1 + (r : ℝ)/40) / seed n r := by
    unfold seed
    field_simp
  rw [e]
  exact h.log_tail hd hr hn

/-- Theorem 3(d). Two groups, until half of the bins are deleted. -/
theorem half_peak {P : Law Book} (h : Start n 2 P) (hr : 1000 ≤ r) (hn : n = 2*r) :
    prob P (fun w => 11.8 * log (1 + 0.32 * (n : ℝ)) < w.peak r) ≤ 8900/n := by
  refine le_trans (h.sub_safe (show 0 < r by omega) (show r ≤ n by omega) ?_) (h.half_two hr hn)
  intro w hw ht
  by_contra! hg
  have h0 := read_peak (by norm_num : (0 : ℝ) < 17/200) (hw _ (by norm_num)) hg
  have h1 : 0 ≤ log (1 + 8/25 * (n : ℝ)) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have e : (0.32 : ℝ) = 8/25 := by norm_num
  rw [e] at ht
  rw [le_div_iff₀ (by norm_num)] at h0
  linarith only [h0, h1, ht]

/-- A million bins, two groups, half of the bins deleted. No bin ever holds 150
or more balls, except with probability at most 0.0089. -/
theorem million_peak {P : Law Book} (h : Start 1000000 2 P) :
    prob P (fun w => 150 ≤ w.peak 500000) ≤ 0.0089 :=
  (h.million (by norm_num) (by norm_num) (by norm_num)).trans (by norm_num)

/-- Lemma 5, with the constants max 4 d and 9 d. Here fund r a is the potential
with exponent a at the moment when r bins are left: the sum of exp (a x) - 1 over
all loads x, plus everything gained by splitting so far. -/
theorem raise_exponent {P : Law Book} (h : Start n d P) (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ≤ n)
    {lam p C : ℝ} (hl : 0 < lam) (hp : 1 < p) (hp' : p ≤ 2)
    (h4 : 4 ≤ C) (hdC : (d : ℝ) ≤ C) (hC : exp lam ≤ C) :
    prob P (fun w => w.fund r (lam*r/n) ≤ C*r ∧
      exp (C^(9*d))*r < w.fund r (d*lam/p*r/n)) ≤ (r : ℝ)^(1-p) := by
  refine (h.lemma_two hd hr hn hl hp hp' h4 hdC hC).trans_eq ?_
  rw [rpow_def_of_pos (by exact_mod_cast hr), mul_comm]

/-- Theorem 3(b). Every adversary, both starts, all 1 ≤ r ≤ n. -/
theorem peak_upper {P : Law Book} (h : Start n d P) (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : r ≤ n) :
    let S := ((n : ℝ)/r) * (1 + log r / (d : ℝ)^(star r))
    let C := 6600*(d : ℝ) + 1280*(d : ℝ)^(star (64*d) + 2)
    P.E (fun w => w.peak r) ≤ C * S ∧
    prob P (fun w => C * S < w.peak r) ≤
      6600*d/r + 1/(d : ℝ)^(star r - (star (64*d) + 2)) :=
  h.upper hd hr hn

lemma stageError_eq (d : ℕ) (hr : 1 ≤ r) : stageError d r = d * log r / √r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  unfold stageError
  rw [exp_neg, ← log_sqrt hr'.le, exp_log (sqrt_pos.mpr hr'), div_eq_mul_inv]

/-- Theorem 3(c). For both starts and any rule for the destinations there is an
adversary that forces the same order for the load at the end. -/
theorem peak_lower (hd : 2 ≤ d) (hr : 1 ≤ r) (hn : 2*r ≤ n) (rule : Rule d)
    (j : ℕ) (x : Loads n) (hs : (j = n ∧ x = fun _ => 0) ∨ (j = 0 ∧ x = fun _ => 1)) :
    let S := ((n : ℝ)/r) * (1 + log r / (d : ℝ)^(star r))
    let D := 24 + 2 * log (128*d)
    ∃ P, Uses n d rule j x 0 P ∧ Start n d P ∧
      S / (32*D + 3318*d) ≤ P.E (fun w => w.finalLoad r) ∧
      prob P (fun w => (w.finalLoad r : ℝ) < S / (32*D)) ≤
        3300*d/r + d * log r / √r := by
  have hf : factor d = 24 + 2 * log (128*d) := by unfold factor fee; ring
  have hx : (∑ i, x i) + j = n := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  have std {Q : Law Book} (h : Run n d j x 0 Q) : Start n d Q := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨P, hP, hb⟩ := force_height hd hr hn rule j x hx std
  have h0 := std hP.run
  have h1 := h0.lower_mean hd hr (by omega) hb
  unfold lowerConstant at h1
  unfold aimLoad lowerError at hb
  rw [hf] at h1 hb
  rw [stageError_eq d hr] at hb
  exact ⟨P, hP, h0, h1, hb⟩

/-- For fixed d both error terms tend to zero as r grows. -/
theorem errors_vanish (hd : 2 ≤ d) :
    Tendsto (fun r : ℕ => 6600*(d : ℝ)/r + 1/(d : ℝ)^(star r - (star (64*d) + 2)))
      atTop (𝓝 0) ∧
    Tendsto (fun r : ℕ => 3300*(d : ℝ)/r + d * log r / √r) atTop (𝓝 0) := by
  refine ⟨upper_vanishes hd, (lower_vanishes d).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with r hr
  unfold lowerError
  rw [stageError_eq d hr]

#print axioms same_game
#print axioms first_peak
#print axioms half_peak
#print axioms million_peak
#print axioms raise_exponent
#print axioms peak_upper
#print axioms peak_lower
#print axioms errors_vanish

end
end Bins.Peak
