import Bins.Witness
import Bins.Peak.History

namespace Bins.Peak
noncomputable section
open Finset Real

variable {s d k : ℕ} {a b c : ℝ} {x : Loads s}

def mark (b : ℝ) (k : ℕ) : ℝ := if b ≤ k then 1 else 0
def tally (b : ℝ) (x : Loads s) := ∑ i, mark b (x i)

lemma mark_nn (b : ℝ) (k : ℕ) : 0 ≤ mark b k := by unfold mark; split <;> norm_num

lemma mark_le {i j : ℕ} (h : i ≤ j) : mark a i ≤ mark a j := by
  unfold mark
  split <;> split <;> norm_num
  exact absurd (le_trans (by assumption) (Nat.cast_le.mpr h)) (by assumption)

lemma tally_nn (b : ℝ) (x : Loads s) : 0 ≤ tally b x := sum_nonneg fun _ _ => mark_nn _ _

lemma tally_lo (h : a ≤ b) (x : Loads s) : tally b x ≤ tally a x := by
  apply sum_le_sum
  intro i _
  unfold mark
  split <;> split <;> norm_num
  exact absurd (le_trans h (by assumption)) (by assumption)

lemma tally_some (h : 0 < tally a x) : ∃ i, a ≤ x i := by
  by_contra! hn
  have hz : tally a x = 0 := sum_eq_zero fun i _ => by simp [mark, (hn i).not_ge]
  linarith

lemma lightest (h : 0 < tally a x) : ∃ i, a ≤ x i ∧ ∀ j, a ≤ x j → x i ≤ x j := by
  obtain ⟨j,hj⟩ := tally_some h
  obtain ⟨i,hi,hm⟩ := exists_min_image (univ.filter (fun j => a ≤ x j)) x
    ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun l hl => hm l (mem_filter.mpr ⟨mem_univ _,hl⟩)⟩

lemma tally_remove (b : ℝ) (x : Loads (s+1)) (i : Fin (s+1)) :
    tally b x = mark b (x i) + tally b (survivors x i) :=
  Fin.sum_univ_succAbove (fun j => mark b (x j)) i

/-- Removing the lightest qualifying bin preserves any quota that the
remaining supply could itself fill. -/
lemma preserve {x : Loads (s+1)} {i : Fin (s+1)} (hm : ∀ j, a ≤ x j → x i ≤ x j)
    (h : c ≤ tally a (survivors x i)) (hb : c ≤ tally b x) :
    c ≤ tally b (survivors x i) := by
  by_cases hi : b ≤ x i
  · refine h.trans (sum_le_sum ?_)
    intro j _
    unfold mark
    split <;> split <;> norm_num
    exact absurd (hi.trans (Nat.cast_le.mpr (hm (i.succAbove j) (by assumption)))) (by assumption)
  rw [tally_remove b x i, mark, ite_eq_right hi, zero_add] at hb
  exact hb

lemma land_ge (x : Loads s) (g : Groups d k) (I : Targets d s) (j : Fin s) :
    x j ≤ land x g I j := Nat.le_add_right _ _

lemma tally_land (b : ℝ) (x : Loads s) (g : Groups d k) (I : Targets d s) :
    tally b x ≤ tally b (land x g I) :=
  sum_le_sum fun j _ => mark_le (land_ge x g I j)

lemma big_group (hd : 0 < d) (g : Groups d k) (hk : a ≤ k) :
    ∃ i, a/d ≤ g.size i := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ g.size univ_nonempty
  have h : k ≤ d*g.size i := by simpa [g.total] using sum_le_sum (s := univ) hi
  exact ⟨i,(div_le_iff₀ (by positivity)).mpr (hk.trans (by rw [mul_comm]; exact_mod_cast h))⟩

lemma land_group (x : Loads s) (g : Groups d k) (I : Targets d s) (i : Fin d) :
    x (I i) + g.size i ≤ land x g I (I i) := by
  unfold land landOn
  apply Nat.add_le_add_left
  simpa using single_le_sum (f := fun j => if I j = I i then g.size j else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma gain (x : Loads s) (g : Groups d k) (I : Targets d s) {i : Fin d}
    (h : c ≤ b + g.size i) :
    tally c x + (mark b (x (I i)) - mark c (x (I i))) ≤ tally c (land x g I) := by
  have h1 : mark b (x (I i)) ≤ mark c (land x g I (I i)) := by
    have h2 : (x (I i) : ℝ) + g.size i ≤ land x g I (I i) := by exact_mod_cast land_group x g I i
    unfold mark
    split <;> split <;> norm_num
    linarith
  rw [add_comm, ← le_sub_iff_add_le, tally, tally, ← sum_sub_distrib]
  refine le_trans (sub_le_sub h1 le_rfl) (single_le_sum
    (f := fun j => mark c (land x g I j) - mark c (x j)) ?_ (mem_univ (I i)))
  exact fun j _ => sub_nonneg.mpr (mark_le (land_ge _ _ _ _))

end
end Bins.Peak
