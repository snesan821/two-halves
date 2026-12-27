import Bins.Peak.Account

namespace Bins.Peak
noncomputable section
open Finset Real
open scoped Classical

variable {d n r s j m : ℕ} {l a v M T B A : ℝ} {day : ℕ → ℝ}
    {x : Loads s} {D : ℝ → ℝ} {P : Law Book} {Q : ℝ}

def bad (n r : ℕ) (l a M T B : ℝ) (D : ℝ → ℝ) (w : Book) :=
  (l = a ∨ D l + w.fund r l ≤ M) ∧ exp B * (n * u a 1 + T) < D a + w.fund r a

def stake (n r : ℕ) (l a M T B : ℝ) (D : ℝ → ℝ) (w : Book) :=
  if bad n r l a M T B D w then T^2 else 0

lemma mass_floor (l : ℝ) (x : Loads (s+1)) (hx : (∑ i, x i)+0 = n) (b : Fin (s+1))
    (g : Groups d (x b)) : l*n + loss l g ≤ pool l x := by
  have h1 {t : ℕ} (y : Loads t) : l * ((∑ i, y i : ℕ) : ℝ) ≤ pool l y := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum fun i _ => by unfold u; linarith only [add_one_le_exp (l*y i)]
  rw [pool_remove l x b, loss, ← hx, add_zero, ← (remove_bin x b).1, Nat.cast_add]
  have h2 := h1 g.size
  rw [g.total] at h2
  unfold cost
  linarith only [h1 (survivors x b),h2]

variable {f : Funding a v T B} (ac : Account d n r l a v M T B A day f)
    (hD : ∀ t, 0 ≤ t → 0 ≤ D t) (hb : Q ≤ B)

include ac hD hb in
lemma cash_out (x : Loads s) (j : ℕ) (w : Book)
    (hh : bad n r l a M T B D w → exp B * (n * u a 1 + T) ≤ cash D x j a) :
    stake n r l a M T B D w ≤ value (d := d) n j f Q D x := by
  have hv := cash_nn hD x j (ac.ha.trans ac.hav)
  have hk := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (f.nonneg _ hb)
  unfold stake
  split
  · rename_i h
    have hu := mul_le_mul_of_nonneg_left (hh h) (exp_pos (-Q)).le
    rw [← mul_assoc, ← exp_add] at hu
    have h1 := le_mul_of_one_le_left (add_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (u_nn ac.ha zero_le_one)) ac.ht) (one_le_exp (show 0 ≤ -Q+B by linarith))
    unfold value shield
    rw [cap_hit ac.ht (h1.trans hu)]
    exact le_add_of_nonneg_right (mul_nonneg hk hv)
  exact shield_nn hk hv

include ac in
theorem Run.cross (run : Run n d j x m P) (hrs : r ≤ s)
    (hx : (∑ i, x i) + j = n) (hD : ∀ t, 0 ≤ t → 0 ≤ D t) (hM : D l ≤ M)
    (hQ : 0 ≤ Q) (hp : Q + reserve n s j l f.initial M A day D ≤ B) :
    P.E (stake n r l a M T B D) ≤ value (d := d) n j f Q D x := by
  have hv := (u_nn ac.ha zero_le_one).trans f.first
  induction run generalizing Q D with
  | finish x m =>
    exact cash_out ac hD (by
      exact le_trans (le_add_of_nonneg_right (add_nonneg (add_nonneg
        (mul_nonneg ac.hA (sub_nonneg.mpr hM)) (ac.pos 1 hrs))
        (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hv (by positivity))))) hp)
      x 0 (last x m) fun h => by simpa [cash, last] using h.2.le
  | @delete s hs x m b g p draw next child ih =>
    have hq : Q ≤ B := by
      simp only [reserve, Nat.cast_zero, zero_mul, add_zero] at hp
      linarith only [hp, ac.pos _ hrs, mul_nonneg ac.hA (sub_nonneg.mpr hM)]
    by_cases he : r = s+1
    · apply p.bound
      intro I
      apply (next I).bound
      exact fun w => cash_out ac hD hq x 0 (note x m g w)
        (fun h => by simpa [cash, note, he] using h.2.le)
    by_cases hu : M + l*n < D l + pool l x
    · apply (Run.delete x m b g draw next child).safe ac.hr hrs hx
      intro w hw
      apply cash_out ac hD hq
      intro h
      rcases h.1 with e | e
      · have hl := (ac.base e).trans hu.le
        simpa [cash, e] using hl
      exact False.elim (hu.not_ge (le_trans (add_le_add le_rfl (hw.live _ ac.hl))
        (e.trans (le_add_of_nonneg_right (mul_nonneg ac.hl (Nat.cast_nonneg _))))))
    change p.E (fun I => (next I).E (fun w => stake n r l a M T B D (note x m g w))) ≤ _
    have hrs' : r ≤ s := by omega
    obtain ⟨q,ha,hv',ht⟩ := ac.pay hrs' g
    refine le_trans (p.mono ?_) (value_delete ac hD hQ hq x b g draw ha hv')
    intro I
    have eq : (fun w => stake n r l a M T B D (note x m g w)) =
        stake n r l a M T B (debit D g) := by
      funext w
      simp only [stake, bad, note, ite_eq_right he, debit, add_assoc]
    rw [eq]
    apply ih I hrs' (by rw [add_zero, land_mass, add_comm, (remove_bin x b).1]; simpa using hx)
      (fun t ht => add_nonneg (hD t ht) (loss_nn ht g)) _
      (add_nonneg hQ ((div_nonneg (pool_nn ac.ha g.size) (by positivity)).trans ha))
    · simp only [reserve, Nat.cast_zero, zero_mul, add_zero] at hp ⊢
      linarith only [hp, ht]
    linarith only [hu,mass_floor l x hx b g]
  | @place inst j x next _ ih =>
    have hq : Q ≤ B := le_trans (le_add_of_nonneg_right (add_nonneg (add_nonneg
      (mul_nonneg ac.hA (sub_nonneg.mpr hM)) (ac.pos n hrs))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hv (by positivity))))) hp
    refine le_trans ((Law.uniform (Fin n)).mono ?_) (value_place ac hD hQ hq x j)
    intro i
    apply ih i hrs (by rw [put_mass]; omega) hD hM
      (add_nonneg hQ (div_nonneg hv (by positivity)))
    unfold reserve at *
    rw [Nat.cast_succ] at hp
    linarith only [hp]
  | mix p next _ ih => exact p.bound fun i => ih i hrs hx hD hM hQ hp

include ac in
theorem Start.cross (h : Start n d P) (hrs : r ≤ n) (hm : 0 ≤ M)
    (hp : A*M + day n + f.initial ≤ B) :
    T^2 * prob P (fun w => (l = a ∨ w.fund r l ≤ M) ∧
      exp B * (n * u a 1 + T) < w.fund r a) ≤
    d*f.credit 0 * (n * u v 1) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast ac.hr.trans_le hrs
  have hv := (u_nn ac.ha zero_le_one).trans f.first
  have e : n * (f.initial / n) = f.initial := by field_simp
  unfold prob
  rw [← Law.scale]
  refine le_trans (le_of_eq (b := P.E (stake n r l a M T B (fun _ => 0))) ?_) ?_
  · congr 1
    funext w
    simp [stake,bad]
  rcases h with h | h
  · refine (h.cross ac hrs (by simp) (fun _ _ => le_rfl) hm le_rfl ?_).trans ?_
    · simpa [reserve,e] using hp
    simp [value, shield, cap, cash, pool]
  refine (h.cross ac hrs (by simp) (fun _ _ => le_rfl) hm le_rfl ?_).trans ?_
  · simp only [reserve, sub_zero, Nat.cast_zero, zero_mul, add_zero, zero_add]
    linarith only [hp,hv]
  simp [value, shield, cap, cash, pool]

end
end Bins.Peak
