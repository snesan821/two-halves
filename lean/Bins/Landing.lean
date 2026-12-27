import Bins.Charge

namespace Bins
noncomputable section
open Real Finset

abbrev Loads (s : ℕ) := Fin s → ℕ
abbrev Targets (d s : ℕ) := Fin d → Fin s

variable {s d k n : ℕ}

def F (x : Loads s) := ∑ j, f (x j)
def S (x : Loads s) := ∑ j, (x j : ℝ)^2
def survivors (x : Loads (s+1)) (b : Fin (s+1)) : Loads s := x ∘ b.succAbove

lemma remove_bin (x : Loads (s+1)) (b : Fin (s+1)) :
    x b + ∑ j, survivors x b j = ∑ j, x j ∧
    f (x b) + F (survivors x b) = F x ∧
    (x b : ℝ)^2 + S (survivors x b) = S x :=
  ⟨(Fin.sum_univ_succAbove x b).symm,
    (Fin.sum_univ_succAbove (fun j => f (x j)) b).symm,
    (Fin.sum_univ_succAbove (fun j => (x j : ℝ)^2) b).symm⟩

lemma F_nonneg (x : Loads s) : 0 ≤ F x := by
  apply sum_nonneg
  intro j _
  by_cases hj : x j = 0
  · simp [f, hj]
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj))

lemma F_cap (x : Loads s) (hx : ∑ j, x j = n) : F x ≤ n * log n := by
  have hn : (∑ j, (x j : ℝ)) = n := by exact_mod_cast hx
  calc
    _ ≤ ∑ j, (x j : ℝ) * log n := by
      apply sum_le_sum
      intro j _
      by_cases hj : x j = 0
      · simp [f, hj]
      have hu := (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hx.le
      exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by exact_mod_cast hu))
        (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul, hn]

variable (x : Loads s) (g : Groups d k) (I : Targets d s)

def landOn (A : Finset (Fin d)) : Loads s := fun j =>
  x j + ∑ i ∈ A, if I i = j then g.size i else 0

def land := landOn x g I univ

/-- The target load just before i lands. Earlier arrivals count even on collisions. -/
def X (i : Fin d) : ℝ := landOn x g I (univ.filter (· < i)) (I i)
def charge := ∑ i, X x g I i

lemma land_mass : (∑ j, land x g I j) = (∑ j, x j) + k := by
  unfold land landOn
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ) (f := fun j i =>
    if I i = j then g.size i else 0)]
  simp [g.total]

lemma increments (u : ℝ → ℝ) :
    (∑ j, u (land x g I j)) - ∑ j, u (x j) =
      ∑ i, (u (X x g I i + g.size i) - u (X x g I i)) := by
  suffices step : ∀ A : Finset (Fin d),
      (∑ j, u (landOn x g I A j)) - ∑ j, u (x j) =
        ∑ i ∈ A, (u ((landOn x g I (A.filter (· < i)) (I i) : ℝ) + g.size i) -
          u (landOn x g I (A.filter (· < i)) (I i))) from step univ
  intro A
  induction A using Finset.induction_on_max with
  | empty => simp [landOn]
  | insert a A ha ih =>
    have hn : a ∉ A := fun h => lt_irrefl _ (ha _ h)
    have eq : (∑ j, u (landOn x g I (insert a A) j)) - ∑ j, u (landOn x g I A j) =
        u ((landOn x g I A (I a) : ℝ) + g.size a) - u (landOn x g I A (I a)) := by
      rw [← sum_sub_distrib, sum_eq_single (I a)]
      · simp [landOn, sum_insert hn, add_comm, add_left_comm]
      · intro j _ hj
        simp [landOn, sum_insert hn, Ne.symm hj]
      · simp
    rw [sum_insert hn, filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem ha,
      ← eq]
    conv_lhs => rw [← sub_add_sub_cancel _ (∑ j, u (landOn x g I A j)) _, ih]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [filter_insert, ite_eq_right (not_lt.mpr (ha _ hi).le)]

theorem deterministic_charge (hd : 2 ≤ d) :
    F (land x g I) - (F x + f k) + h * k ≤ c + L * charge x g I := by
  have hm := sum_le_sum (s := univ) fun i _ => show
      f (X x g I i + g.size i) - f (X x g I i) ≤
      f (g.size i) + X x g I i * L + (g.size i : ℝ) * log (4/3) by
    linarith only [merge (show 0 ≤ X x g I i from Nat.cast_nonneg _) (Nat.cast_nonneg (g.size i))]
  rw [← increments, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, g.mass] at hm
  rw [h_eq]
  unfold F charge
  linarith only [hm, g.loss hd]

theorem square_update :
    S (land x g I) - S x =
      (∑ i, (g.size i : ℝ)^2) + 2 * ∑ i, (g.size i : ℝ) * X x g I i := by
  unfold S
  rw [increments x g I (fun z => z^2), mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

#print axioms deterministic_charge

end
end Bins
