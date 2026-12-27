import Bins.Peak.Raise

namespace Bins.Peak
noncomputable section
open Real Finset
variable {n r d : ℕ} {C l a v e z : ℝ} {P : Law Book}

lemma budget_cap (hc : 4 ≤ C) {R N x : ℝ} (hr : 0 < R) (hn : 1 ≤ N)
    (hu : N*x ≤ C^2*R) (hs : R ≤ N) :
    6*C^3 / R * (C*R) + (N * (2*C^2*(x/R)) + C^2) + x ≤ C^8 := by
  have hc' : 1 ≤ C := by linarith
  have h1 : x ≤ C^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < N by linarith)
    linarith only [hu, mul_le_mul_of_nonneg_left hs (sq_nonneg C)]
  have h2 : N * (2*C^2*(x/R)) ≤ 2*C^4 := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hr]
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg C)]
  have h3 : 6*C^3/R*(C*R) = 6*C^4 := by field_simp
  have h4 : 16 ≤ C^4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hc 4]
  linarith only [h1,h2,h3,pow_le_pow_right₀ hc' (show 2 ≤ 4 by decide),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ C^4 by positivity), show 0 ≤ C^4 by positivity]

lemma upper_cap (hc : 4 ≤ C) {R y : ℝ} (hr : 0 < R) (hy : y ≤ C^2*R) :
    exp (C^8) * (y + exp (C^8) * (C^3*R)) ≤ exp (C^9) * R := by
  have hc' : 1 ≤ C := by linarith
  have h1 : 2*C^3 ≤ exp (C^8) := by
    have h := pow_le_pow_right₀ hc' (show 4 ≤ 8 by decide)
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ C^3 by positivity),
      show 0 ≤ C^3 by positivity, h, add_one_le_exp (C^8)]
  have h2 : y ≤ exp (C^8)*(C^3*R) :=
    (hy.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc' (by decide)) hr.le)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
  have h3 : C^8 + (C^8 + C^8) ≤ C^9 := by
    linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ C^8 by positivity),
      show 0 ≤ C^8 by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_le_exp.mpr h3) hr.le)
  rw [exp_add, exp_add]
  linarith only [mul_le_mul_of_nonneg_left h2 (exp_pos (C^8)).le,
    mul_le_mul_of_nonneg_right h1 (show 0 ≤ exp (C^8)^2 * R by positivity)]

/-- One raising step. The lower fund and higher fund are evaluated on
the identical play. No independence between them is assumed. -/
theorem Start.amplify (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n)
    (hc : 4 ≤ C) (hdc : (d:ℝ) ≤ C) (hl : 0 ≤ l) (hlv : l ≤ v) (hvl : v ≤ d*l)
    (hev : exp v ≤ C) (hu : n * u v 1 ≤ C^2*r)
    (ha : 0 ≤ a) (hla : l < a) (hav : a + e*a ≤ v)
    (he : 0 ≤ e) (he' : e ≤ 1) (hz : z ≤ e*log r) :
    prob P (fun w => w.fund r l ≤ C*r ∧ exp (C^9)*r < w.fund r a) ≤ exp (-z) := by
  have hc' : 1 ≤ C := by linarith
  have hR : 0 < (r:ℝ) := by positivity
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hn' : (r:ℝ) ≤ n := by exact_mod_cast hn
  have hv := hl.trans hlv
  have ha' : a ≤ v := by linarith [mul_nonneg he ha]
  let day := clock r (2*C^2*(u v 1/r)) (C^2)
  let T := exp (C^8) * (C^3*r)
  have hT : (r:ℝ) ≤ T := by
    exact (le_mul_of_one_le_left hR.le (one_le_pow₀ hc')).trans
      (le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity)))
  have ht := hR.trans_le hT
  let f := flatRate ha' (by positivity : 0 ≤ T * exp (-z))
    (clip_gap ha hv hav he hz hr' hT he') (C^8)
  have ac : Account d n r l a v (C*r) T (C^8) (6*C^3/r) day f :=
    ⟨by omega,hr,hl,ha,ha',ht.le,by positivity,
      fun e => False.elim (hla.ne e),
      fun _ hs => clock_nn hR (mul_nonneg (by positivity)
        (div_nonneg (u_nn hv zero_le_one) hR.le)) (sq_nonneg _) (by exact_mod_cast hs),
      fun hs g => ⟨_,div_le_div_of_nonneg_right (cost_mono ha' g) (Nat.cast_nonneg _),
        (one_mul _).ge,raise_pay hl hv hvl hlv hd hc hdc hev ((exp_le_exp.mpr hlv).trans hev)
        hR (by exact_mod_cast hs) g⟩⟩
  have h0 := u_nn hv zero_le_one
  have hb : 6*C^3/r * (C*r) + day n + u v 1 ≤ C^8 := by
    refine le_trans (add_le_add (add_le_add le_rfl (clock_cap hR (sq_nonneg _))) le_rfl) ?_
    exact budget_cap hc hR (hr'.trans hn') hu hn'
  have hg := h.cross ac hn (by positivity) hb
  simp only [f,flatRate, sub_zero, ← mul_assoc] at hg
  have hh := upper_cap hc hR ((mul_le_mul_of_nonneg_left (u_mono ha' zero_le_one)
    (Nat.cast_nonneg n)).trans hu)
  apply le_of_mul_le_mul_left _ (show 0 < T^2 by positivity)
  refine (mul_le_mul_of_nonneg_left (sub_event fun w hw =>
    ⟨Or.inr hw.1, hh.trans_lt hw.2⟩) (sq_nonneg T)).trans (hg.trans ?_)
  have h1 : (exp (C^8)-1)*(n*u v 1) ≤ exp (C^8)*(C^2*r) :=
    mul_le_mul (sub_le_self _ zero_le_one) hu (mul_nonneg (Nat.cast_nonneg n) h0) (exp_pos _).le
  have h2 : d*((exp (C^8)-1)*(n*u v 1)) ≤ T := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_right hdc (show 0 ≤ exp (C^8)*C^2*r by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ T*exp (-z))]

/-- Lemma 5 of the paper, with C* = max(4,d),
K = 9d and failure exp((1-p) log r). -/
theorem Start.lemma_two (h : Start n d P) (hd : 2 ≤ d) (hr : 0 < r) (hn : r ≤ n)
    {p t : ℝ} (ht : 0 < t) (hp : 1 < p) (hp' : p ≤ 2)
    (hc : 4 ≤ C) (hdc : (d:ℝ) ≤ C) (het : exp t ≤ C) :
    prob P (fun w => w.fund r (t*r/n) ≤ C*r ∧
      exp (C^(9*d))*r < w.fund r (d*t/p*r/n)) ≤ exp ((1-p)*log r) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans_le hn
  have hp0 : 0 < p := by linarith
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hc' : 1 ≤ C := by linarith
  let D := C^d
  let l := t*r/n
  let v := d*l
  let a := d*t/p*r/n
  have hD : C ≤ D := by
    simpa using pow_le_pow_right₀ hc' (show 1 ≤ d by omega)
  have hC : C^2 ≤ D := pow_le_pow_right₀ hc' hd
  have hl : 0 < l := by unfold l; positivity
  have ha : 0 < a := by unfold a; positivity
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) hl.le
  have hlv : l ≤ v := le_mul_of_one_le_left hl.le (by linarith)
  have he : exp v ≤ D := by
    have hlt : l ≤ t := by
      rw [show l = t*((r:ℝ)/n) by unfold l; ring]
      exact mul_le_of_le_one_right ht.le ((div_le_one hn').mpr (by exact_mod_cast hn))
    unfold v D
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le ((exp_le_exp.mpr hlt).trans het) d
  have hu : n*u v 1 ≤ D^2*r := by
    have h0 : d*t ≤ D := (mul_le_mul hdc
      (show t ≤ C by linarith only [het,add_one_le_exp t]) ht.le (by linarith)).trans
        (by rw [← sq]; exact hC)
    have h1 : n*v = d*t*r := by unfold v l; field_simp
    have h2 := u_upper (z := v) 1
    rw [mul_one] at h2
    refine (mul_le_mul_of_nonneg_left h2 hn'.le).trans ?_
    rw [← mul_assoc,h1,mul_right_comm (d*t),sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h0 he (exp_pos _).le
      (by linarith)) (Nat.cast_nonneg r)
  have hgap : a + (p-1)*a = v := by unfold a v l; field_simp; ring
  have hpow : C^(9*d) = D^9 := by rw [Nat.mul_comm,pow_mul]
  have hbig : C ≤ exp (C^(9*d)) := by
    have := pow_le_pow_right₀ hc' (show 1 ≤ 9*d by omega)
    rw [pow_one] at this
    linarith only [this,add_one_le_exp (C^(9*d))]
  by_cases hla : l < a
  · rw [show (1-p)*log r = -((p-1)*log r) by ring]
    refine (sub_event ?_).trans (h.amplify hd hr hn (hc.trans hD) (hdc.trans hD)
      hl.le hlv le_rfl he hu ha.le hla hgap.le (by linarith) (by linarith) le_rfl)
    exact fun w hw => ⟨hw.1.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg r)),
      by rw [← hpow]; exact hw.2⟩
  have heq : a = l := by
    have h1 : l ≤ a := by
      apply le_of_mul_le_mul_left _ hp0
      unfold v at hgap
      linarith only [hgap,mul_le_mul_of_nonneg_right (hp'.trans hd') hl.le]
    exact le_antisymm (le_of_not_gt hla) h1
  apply P.bound
  intro w
  split
  · rename_i h1
    have hh : exp (C^(9*d))*r < w.fund r a := h1.2
    rw [heq] at hh
    exact False.elim (hh.not_ge (h1.1.trans (mul_le_mul_of_nonneg_right hbig (by positivity))))
  exact (exp_pos _).le

end
end Bins.Peak
