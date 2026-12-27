import Bins.Peak.Amplify

namespace Bins.Peak
noncomputable section
open Real

def tower : ℕ → ℝ
  | 0 => 1
  | i+1 => exp (tower i)

lemma tower_ge (i : ℕ) : (i:ℝ) + 1 ≤ tower i := by
  induction i with
  | zero => simp [tower]
  | succ i ih =>
    rw [tower, Nat.cast_succ]
    linarith only [ih,add_one_le_exp (tower i)]

lemma tower_mono : Monotone tower := monotone_nat_of_le_succ fun i => by
  rw [tower]
  linarith only [add_one_le_exp (tower i)]

lemma above (x : ℝ) : ∃ i : ℕ, x ≤ tower i := by
  obtain ⟨i,hi⟩ := exists_nat_gt x
  exact ⟨i, by linarith [tower_ge i]⟩

/-- Number of natural logarithms to reach at most one. -/
def star (x : ℝ) := Nat.find (above x)

lemma star_upper (x : ℝ) : x ≤ tower (star x) := Nat.find_spec (above x)
lemma star_lower {x : ℝ} {i : ℕ} (h : i < star x) : tower i < x :=
  lt_of_not_ge (Nat.find_min (above x) h)
lemma star_le {x : ℝ} {i : ℕ} (h : x ≤ tower i) : star x ≤ i := Nat.find_min' (above x) h

def offset (d : ℕ) := star (64*d)
def rounds (d r : ℕ) := star r - (offset d + 2)
def level (d i : ℕ) := tower (offset d + i)
def ceilingAt (d i : ℕ) := exp (level d i / 16)

variable {d r i : ℕ}

lemma exp_sq {x : ℝ} (hx : 0 ≤ x) : x^2 ≤ 4*exp x := by
  have h1 : x/2 ≤ exp (x/2) := by linarith [add_one_le_exp (x/2)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq (exp _), ← exp_add, add_halves] at h2
  linarith

lemma level_step (d i : ℕ) : level d (i+1) = exp (level d i) := by
  unfold level
  rw [← Nat.add_assoc, tower]

lemma level_big (hd : 2 ≤ d) (i : ℕ) :
    64*(d:ℝ)*((i:ℝ)+1)^2 ≤ level d i := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  induction i with
  | zero => simpa [level,offset] using star_upper (64*d)
  | succ i ih =>
    have h : 64*d ≤ level d i := by
      exact (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (show 1 ≤ (i:ℝ)+1 by simp) (n := 2))).trans ih
    have h1 : 16 ≤ level d i := by linarith
    rw [level_step,Nat.cast_succ]
    have h2 : ((i:ℝ)+1+1)^2 ≤ 4*((i:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
    linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 64*(d:ℝ) by positivity),
      ih, mul_le_mul_of_nonneg_right h1 (show 0 ≤ level d i by linarith),
      exp_sq (show 0 ≤ level d i by linarith)]

lemma level_min (d i : ℕ) : 64*d ≤ level d i :=
  (star_upper (64*d)).trans (tower_mono (Nat.le_add_right _ _))

lemma ceiling_min (hd : 2 ≤ d) (i : ℕ) : 4 ≤ ceilingAt d i ∧ (d:ℝ) ≤ ceilingAt d i := by
  unfold ceilingAt
  constructor <;> linarith [level_min d i, add_one_le_exp (level d i / 16),
    show 2 ≤ (d:ℝ) by exact_mod_cast hd]

lemma ceiling_step (hd : 2 ≤ d) (i : ℕ) :
    ceilingAt d i ^ 9 ≤ level d (i+1) / 16 := by
  rw [level_step,ceilingAt, ← exp_nat_mul]
  push_cast
  have h1 : 16 ≤ exp (7*level d i / 16) := by
    linarith [level_min d i, add_one_le_exp (7*level d i/16),
      show 2 ≤ (d:ℝ) by exact_mod_cast hd]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16)]
  refine (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

lemma room (h : 0 < rounds d r) : level d (rounds d r) ≤ log r := by
  have hs : offset d + rounds d r + 1 < star r := by unfold rounds at *; omega
  have he := star_lower hs
  rw [tower] at he
  exact (le_log_iff_exp_le ((exp_pos _).trans he)).mpr he.le

lemma round_cost (hd : 2 ≤ d) (h : 0 < rounds d r) :
    2 * rounds d r * (d:ℝ) ≤ (1/(2*((rounds d r:ℝ)+1))) * log r := by
  have h1 := (level_big hd _).trans (room h)
  rw [one_div, le_inv_mul_iff₀ (by positivity)]
  linarith only [h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
    (sq_nonneg ((rounds d r:ℝ)+1)), show 0 ≤ (d:ℝ)*(rounds d r+1) by positivity]

lemma cost_small (hd : 2 ≤ d) (j : ℕ) :
    (j:ℝ)*exp (-(2*j*(d:ℝ))) ≤ 1/(d:ℝ)^j := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h1 : (j:ℝ) ≤ exp (j*d) := by
    linarith only [add_one_le_exp (j*d),le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) j)
      (show 1 ≤ (d:ℝ) by exact_mod_cast (show 1 ≤ d by omega))]
  have h2 : (d:ℝ)^j ≤ exp (j*d) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hd'.le (by linarith [add_one_le_exp d]) j
  rw [exp_neg, le_div_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (exp_pos _),one_mul]
  refine (mul_le_mul h1 h2 (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

end
end Bins.Peak
