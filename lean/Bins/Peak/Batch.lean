import Bins.Peak.Promotion

namespace Bins.Peak.Aim
noncomputable section
open Real Finset

variable {s d : ℕ} {a b c C Y B E : ℝ} {x : Loads s} {p : Aim d}

/-- N is both a supply of deletable bins and a budget above the horizon. -/
structure Enough (p : Aim d) (a N : ℝ) (x : Loads s) : Prop where
  room : p.r + N ≤ s
  size : s ≤ 2*p.r
  stock : N ≤ tally a x

lemma Enough.weaken {N M : ℝ} (h : p.Enough a N x) (hle : M ≤ N) : p.Enough a M x :=
  ⟨by linarith only [h.room,hle],h.size,hle.trans h.stock⟩

lemma Enough.remaining {N : ℝ} (h : p.Enough a N x) (hn : 0 ≤ N) : p.r ≤ s :=
  Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_right hn).trans h.room)

def penalty (p : Aim d) (c C Y : ℝ) (m : ℕ) (x : Loads s) :=
  exp (Y - tally c x - m * (C/(8*p.r)))

/-- Keep deleting the lightest source until the new quota is met or
the batch runs out of draws. Stop as soon as the quota is met. -/
lemma batch (p : Aim d) (ha : 0 ≤ a) (hb : c = b + a/d) (hc : 0 < C) (hB : C ≤ B)
    (hy : Y ≤ C/2) (he : 0 ≤ E)
    (next : ∀ {s} (x : Loads s), p.Enough a B x → Y ≤ tally c x → p.Can x E)
    (m : ℕ) (h : p.Enough a (B+m) x) (hx : C ≤ tally b x) :
    p.Can x (E + p.penalty c C Y m x) := by
  induction m generalizing s with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at h
    rcases le_total Y (tally c x) with ht | ht
    · exact (next x h ht).weaken (le_add_of_nonneg_right (exp_pos _).le)
    apply p.trivial_can (p.hr.trans_le (h.remaining (by linarith)))
    unfold penalty
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact (one_le_exp (sub_nonneg.mpr ht)).trans (le_add_of_nonneg_left he)
  | succ m ih =>
    by_cases ht : Y ≤ tally c x
    · exact (next x (h.weaken (le_add_of_nonneg_right (Nat.cast_nonneg _))) ht).weaken
        (le_add_of_nonneg_right (exp_pos _).le)
    have h0 : 0 < B+(m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
    cases s with
    | zero => have := h.room; push_cast at this; linarith [Nat.cast_nonneg (α := ℝ) p.r]
    | succ s =>
      have hroom : p.r + (B+(m:ℝ)) ≤ (s:ℝ) := by
        have := h.room
        push_cast at this
        linarith
      have hu : s ≤ 2*p.r := Nat.le_of_succ_le h.size
      have hs : p.r ≤ s := Nat.cast_le (α := ℝ) |>.mp ((le_add_of_nonneg_right h0.le).trans hroom)
      obtain ⟨i,hi,hm⟩ := lightest (lt_of_lt_of_le
        (show 0 < B+((m+1:ℕ):ℝ) by push_cast; linarith) h.stock)
      let g := rounded p.hd (x i)
      let y := survivors x i
      have h1 : B+(m:ℝ) ≤ tally a y := by
        have := h.stock
        rw [tally_remove _ _ i, mark, ite_eq_left hi,Nat.cast_succ] at this
        unfold y
        linarith
      have h2 : C ≤ tally b y :=
        preserve hm (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) m]) h1) hx
      have h3 : tally c y ≤ C/2 := by
        rw [tally_remove _ _ i] at ht
        unfold y
        linarith only [hy,ht,mark_nn c (x i)]
      obtain ⟨j,hj⟩ := big_group p.hd g hi
      refine p.step hs i g (cost := fun I => E + p.penalty c C Y m (land y g I)) ?_ ?_
      · exact fun I => ih ⟨hroom,hu,h1.trans (tally_land a y g I)⟩ (h2.trans (tally_land b y g I))
      have h4 : tally c x = tally c y := by
        rw [tally_remove _ _ i,mark,ite_eq_right,zero_add]
        intro hci
        have hh' : tally a x ≤ tally c x := by
          apply sum_le_sum
          intro l _
          unfold mark
          split <;> split <;> norm_num
          exact absurd (hci.trans (Nat.cast_le.mpr (hm l (by assumption)))) (by assumption)
        have := h.stock
        push_cast at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      let law := p.rule.pick (p.hr.trans_le hs)
      have hd' : 0 < (p.r:ℝ) := by exact_mod_cast p.hr
      have hp := promotion y g law.property hd' (by exact_mod_cast hu)
        (show b ≤ c by rw [hb]; exact le_add_of_nonneg_right (by positivity))
        (show c ≤ b + g.size j by linarith) hc.le h2 h3
      rw [Law.add, Law.const]
      refine add_le_add le_rfl ?_
      have eq (I : Targets d s) : p.penalty c C Y m (land y g I) =
          exp (Y-m*(C/(8*p.r))) * exp (-tally c (land y g I)) := by
        rw [penalty, ← exp_add]; congr 1; ring
      simp only [eq,Law.scale]
      refine (mul_le_mul_of_nonneg_left hp (exp_pos _).le).trans_eq ?_
      rw [penalty,h4,Nat.cast_succ,← exp_add]
      congr 1
      ring

end
end Bins.Peak.Aim
