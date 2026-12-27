import Bins.Moments

namespace Bins
noncomputable section
open Real Finset

variable {s d n : ℕ} {α : Type} {p : Law α}

/-- Normalized cost including the entropy still held by the bins. -/
def D (n d : ℕ) (x : Loads s) (m : ℕ) : ℝ :=
  (F x + h * m) / (4 * L * d * n)

def V (n : ℕ) (x : Loads s) := S x / (n : ℝ)^2

lemma V_nonneg (x : Loads s) : 0 ≤ V n x :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Clock t counts the bins plus the unplaced balls *after* this step.
The same bounds work during initialization and during deletions. -/
structure Step (p : Law α) (t a v : ℝ) (a' v' : α → ℝ) : Prop where
  pos : 0 < t
  drift : t^2 * p.E v' ≤ t^2 * v + 16
  increment : ∃ y : α → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 2 ∧ 4 * (a' i - a) ≤ y i) ∧
    t * p.E y ≤ 4 ∧ t^2 * p.E (fun i => y i ^ 2) ≤ 8 + 8 * t * v

lemma normalize {t B A : ℝ} {B' A' u : α → ℝ}
    (ht : 0 < t) (hts : t ≤ 2 * s) (hsn : s ≤ n)
    (hm : Moments p s n B B' u) (hd : 2 ≤ d)
    (ha : ∀ i, A' i - A ≤ L * d * (1 + u i)) :
    Step p t (A / (4 * L * d * n)) (B / (n : ℝ)^2)
      (fun i => A' i / (4 * L * d * n)) (fun i => B' i / (n : ℝ)^2) := by
  have hs : 0 < (s : ℝ) := by linarith
  have hn : (0 : ℝ) < n := hs.trans_le (Nat.cast_le.mpr hsn)
  have htn := hts.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsn) (by norm_num))
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hL := L_pos
  refine ⟨ht, ?_, fun i => (n : ℝ)⁻¹ * (1 + u i), ?_, ?_, ?_⟩
  · simp only [div_eq_inv_mul, Law.scale]
    have h1 := mul_le_mul_of_nonneg_left hm.drift (sq_nonneg t)
    have h2 : t^2 * (4 * ((n : ℝ)/s)^2) ≤ 16 * (n : ℝ)^2 := by
      field_simp
      nlinarith only [hts, ht, hs]
    field_simp
    linarith only [h1, h2]
  · intro i
    obtain ⟨hl, hu⟩ := hm.cap i
    refine ⟨by positivity, ?_, ?_⟩
    · rw [inv_mul_le_iff₀ hn]
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn)
      linarith
    · rw [← sub_div]
      field_simp
      linarith only [ha i]
  · rw [Law.scale, Law.add, Law.const]
    have hu := p.nonneg fun i => (hm.cap i).1
    have hu' := mul_le_mul_of_nonneg_right hts hu
    field_simp
    linarith only [hu', htn, hm.first]
  · have hy (i) : ((n : ℝ)⁻¹ * (1 + u i))^2 ≤ (n : ℝ)⁻¹^2 * (2 + 2 * u i ^ 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1-u i)]) (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left (p.mono hy) (sq_nonneg _)).trans ?_
    rw [Law.scale, Law.add, Law.const, Law.scale]
    have h2 := mul_le_mul_of_nonneg_right hts (p.nonneg fun i => sq_nonneg (u i))
    have h3 : t * p.E (fun i => u i ^ 2) ≤ 4 * B := by linarith only [h2, hm.second]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h3 ht.le, htn, ht, hn]

def single : Groups 1 1 where
  size _ := 1
  total := by simp
  even := by simp

def put (x : Loads n) (i : Fin n) := land x single (fun _ => i)

lemma put_mass (x : Loads n) (i : Fin n) :
    (∑ j, put x i j) = (∑ j, x j) + 1 := land_mass _ _ _

lemma put_change (x : Loads n) (i : Fin n) (u : ℝ → ℝ) :
    (∑ j, u (put x i j)) - ∑ j, u (x j) = u ((x i : ℝ) + 1) - u (x i) := by
  simpa [put, X, landOn, single] using increments x single (fun _ => i) u

lemma put_step [NeZero n] (hd : 2 ≤ d) (x : Loads n) (hx : ∑ j, x j ≤ n)
    {t : ℝ} (ht : 0 < t) (htn : t ≤ 2 * n) :
    Step (Law.uniform (Fin n)) t (D n d x 0) (V n x)
      (fun i => D n d (put x i) 0) (fun i => V n (put x i)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let q := Law.uniform (Fin n)
  have hE (u : Fin n → ℝ) : q.E u * n = ∑ i, u i := by
    change (∑ i, u i) / (Fintype.card (Fin n) : ℝ) * n = _
    rw [Fintype.card_fin, div_mul_cancel₀ _ hn.ne']
  have h1 : q.E (fun i => x i) * n ≤ n := by rw [hE]; exact_mod_cast hx
  apply normalize (s := n) (u := fun i => x i) ht htn le_rfl _ hd
  · intro i
    have h2 := merge (Nat.cast_nonneg (α := ℝ) (x i)) zero_le_one
    have h3 : log (4/3) ≤ L := log_le_log (by norm_num) (by norm_num)
    have h4 : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have h5 := mul_le_mul_of_nonneg_right h4
      (mul_nonneg L_pos.le (show (0 : ℝ) ≤ 1 + x i by positivity))
    have hz : f 1 = 0 := by simp [f]
    unfold F L at *
    linarith only [h2, h3, h5, hz, put_change x i f]
  · constructor
    · exact fun i => ⟨Nat.cast_nonneg _, Nat.cast_le.mpr
        ((single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx)⟩
    · exact h1
    · rw [hE]
      unfold S
      linarith [show 0 ≤ ∑ i, (x i : ℝ)^2 from sum_nonneg (fun _ _ => sq_nonneg _)]
    · have hi (i) : S (put x i) = S x + (2 * x i + 1) := by
        unfold S
        linarith only [put_change x i (fun z => z^2)]
      have hu : q.E (fun i => x i) ≤ 1 := by
        apply le_of_mul_le_mul_right _ hn
        linarith only [h1]
      simp only [hi, Law.add, Law.const, Law.scale, div_self hn.ne']
      change S x + (2 * q.E (fun i => x i) + 1) ≤ _
      linarith

lemma deletion_step {hs : 0 < s} {q : Law (Targets d s)}
    (hd : 2 ≤ d) (hsn : s ≤ n) (x : Loads (s+1)) (hx : ∑ j, x j = n)
    (b : Fin (s+1)) (g : Groups d (x b)) (hq : Draw d hs q) (m : ℕ) :
    Step q s (D n d x m) (V n x)
      (fun I => D n d (land (survivors x b) g I) (m + x b))
      (fun I => V n (land (survivors x b) g I)) := by
  obtain ⟨hm,hf,hv⟩ := remove_bin x b
  have h0 := round_moments _ g (by rw [add_comm, hm, hx]) hsn hd hq
  rw [add_comm, hv] at h0
  apply normalize (by exact_mod_cast hs) (by linarith) hsn h0 hd
  intro I
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hc : c ≤ L * d :=
    (show c ≤ L from log_le_log (by norm_num) (by norm_num)).trans
      (le_mul_of_one_le_right L_pos.le (by exact_mod_cast (show 1 ≤ d by omega)))
  rw [U, mul_add, mul_one, mul_assoc L (d : ℝ), mul_div_cancel₀ _ hd'.ne']
  push_cast
  linarith only [hc, hf, deterministic_charge (survivors x b) g I hd]

end
end Bins
