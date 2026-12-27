import Bins.Game

namespace Bins
noncomputable section
open Real Finset

variable {s n d : ℕ}

/-- A legal ordering with the larger groups first. -/
def rounded (hd : 0 < d) (k : ℕ) : Groups d k where
  size i := (if i.val < k % d then 1 else 0) + k / d
  total := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (if i < k % d then 1 else 0) + k / d),
      sum_add_distrib, sum_boole]
    have he : (range d).filter (· < k % d) = range (k % d) := by
      ext i
      simp only [mem_filter, mem_range, and_iff_right_iff_imp]
      exact fun h => h.trans (Nat.mod_lt _ hd)
    simp [he, Nat.mod_add_div]
  even := by intro i j; split <;> split <;> omega

/-- With m moves made and s bins left, the later deletions cost at least the
average load each. -/
def Forced (n s m : ℕ) (R : Trace) :=
  ∀ r : ℕ, 1 ≤ r → r ≤ s → (m : ℝ) + ∑ j ∈ Ico r s, (n : ℝ)/(j+1) ≤ R r

lemma forced_step (m k : ℕ) (hk : n ≤ (s+1)*k)
    (R : Trace) (hr : Forced n s (m+k) R) : Forced n (s+1) m (record (s+1) m R) := by
  intro r h1 h2
  by_cases he : r = s+1
  · subst r
    simp [record]
  have ha : (n : ℝ)/(s+1) ≤ k := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hk
  have hb := hr r h1 (by omega)
  simp only [record, ite_eq_right he]
  rw [sum_Ico_succ_top (by omega)]
  push_cast at hb
  linarith only [ha,hb]

/-- The sum of the averages is at least half the logarithm. -/
lemma half_log {r s : ℕ} (hr : 1 ≤ r) (hs : r ≤ s) :
    (n : ℝ)/2 * log ((s : ℝ)/r) ≤ ∑ j ∈ Ico r s, (n : ℝ)/(j+1) := by
  induction s, hs using Nat.le_induction with
  | base =>
    have : (r : ℝ) ≠ 0 := by positivity
    simp [div_self this]
  | succ s hs ih =>
    have ht : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
    have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have ha : (n : ℝ)/2 * log (((s : ℝ)+1)/s) ≤ (n : ℝ)/(s+1) := by
      have hu := log_le_sub_one_of_pos (show 0 < ((s : ℝ)+1)/s by positivity)
      rw [show ((s : ℝ)+1)/s - 1 = 1/s by field_simp; ring] at hu
      refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n : ℝ)/2)).trans ?_
      have h1 : (1 : ℝ) ≤ s := by exact_mod_cast hr.trans hs
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]
    rw [sum_Ico_succ_top hs]
    push_cast
    rw [log_div (by positivity) (by positivity)] at ha ih ⊢
    linarith only [ha,ih]

lemma prob_one {P : Law Trace} {A B : Trace → Prop}
    (ha : prob P A = 1) (hh : ∀ R, A R → B R) : prob P B = 1 := by
  apply le_antisymm
  · exact P.bound fun R => by split <;> norm_num
  exact ha.ge.trans (prob_mono hh)

/-- The adversary chooses a current fullest bin before any draws. The
witness is constructed all the way down to one bin, even for rare branches. -/
theorem fullest (hd : 0 < d) (hs : 0 < s) (x : Loads s) (hx : ∑ j, x j = n)
    (m : ℕ) : ∃ P, Play n d 0 x m P ∧ prob P (Forced n s m) = 1 := by
  induction s generalizing m with
  | zero => omega
  | succ s ih =>
    by_cases hz : s = 0
    · subst s
      refine ⟨_, Play.finish x m, ?_⟩
      have he : Forced n 1 m (fun _ => m) := by
        intro r hr hr'
        obtain rfl : r = 1 := by omega
        simp
      simp [prob, Law.pure, he]
    have hs' : 0 < s := by omega
    obtain ⟨b,_,hb⟩ := exists_max_image univ x univ_nonempty
    let g := rounded hd (x b)
    let y := fun I : Targets d s => land (survivors x b) g I
    have hmass (I) : ∑ j, y I j = n := by
      unfold y
      rw [land_mass, add_comm, (remove_bin x b).1, hx]
    choose next play lower using (fun I => ih hs' (y I) (hmass I) (m+x b))
    refine ⟨_, Play.delete x m b g (Draw.independent (hs := hs')) next play, ?_⟩
    have hk : n ≤ (s+1) * x b := by
      simpa [hx] using sum_le_sum (s := univ) hb
    have hu (I) : prob (next I) (fun R => Forced n (s+1) m (record (s+1) m R)) = 1 :=
      prob_one (lower I) (forced_step m (x b) hk)
    change (iid d hs').E (fun I => prob (next I)
      (fun R => Forced n (s+1) m (record (s+1) m R))) = 1
    simp only [hu, Law.const]

theorem fill_fullest [NeZero n] (hd : 0 < d) (j : ℕ) (x : Loads n)
    (hx : (∑ i, x i) + j = n) :
    ∃ P, Play n d j x 0 P ∧ prob P (Forced n n 0) = 1 := by
  induction j generalizing x with
  | zero => exact fullest hd (Nat.pos_of_ne_zero (NeZero.ne _)) x (by simpa using hx) 0
  | succ j ih =>
    choose next play lower using fun i => ih (put x i) (by rw [put_mass]; omega)
    refine ⟨_, Play.place x next play, ?_⟩
    change (Law.uniform (Fin n)).E (fun i => prob (next i) (Forced n n 0)) = 1
    simp only [lower, Law.const]

end
end Bins
