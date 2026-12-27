import Bins.Peak.History
namespace Bins.Peak
noncomputable section
open Finset

variable {r n d s j m : ℕ} {x : Loads s} {Q : Law Book}

lemma pool_top {a : ℝ} (ha : 0 ≤ a) (x : Loads s) : u a (top x) ≤ pool a x := by
  cases s with
  | zero => simp [top, pool]
  | succ s =>
    obtain ⟨i,_,hi⟩ := exists_max_image univ x univ_nonempty
    exact (u_inc ha (Nat.cast_le.mpr (top_le x (fun j => hi j (mem_univ _))))).trans
      (single_le_sum (f := fun j => u a (x j)) (fun _ _ => u_nn ha (Nat.cast_nonneg _)) (mem_univ i))

structure Safe (r n : ℕ) (x : Loads s) (w : Book) : Prop where
  avg : n ≤ r * w.finalLoad r
  below : w.finalLoad r ≤ w.peak r
  bound : w.peak r ≤ n
  live : ∀ a : ℝ, 0 ≤ a → pool a x ≤ w.fund r a
  high : ∀ a : ℝ, 0 ≤ a → u a (w.peak r) ≤ w.fund r a

lemma top_range (x : Loads s) (hx : ∑ i, x i = n) :
    n ≤ s * top x ∧ top x ≤ n := by
  constructor
  · simpa [hx] using sum_le_sum (s := univ) fun i _ => le_top x i
  exact top_le x fun i => (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hx.le

theorem Run.safe (run : Run n d j x m Q) (hr : 0 < r) (hrs : r ≤ s)
    (hx : (∑ i, x i) + j = n) {f : Book → ℝ} {c : ℝ}
    (h : ∀ w, Safe r n x w → f w ≤ c) : Q.E f ≤ c := by
  induction run generalizing f with
  | finish x m =>
    obtain rfl : r = 1 := by omega
    obtain ⟨hl,hu⟩ := top_range x (by simpa using hx : ∑ i, x i = n)
    exact h (last x m) ⟨hl, le_rfl, hu, fun _ _ => le_rfl, fun _ ha => pool_top ha x⟩
  | @delete s _ x m b g p hp next _ ih =>
    simp only [add_zero] at hx
    change p.E (fun I => (next I).E (fun w => f (note x m g w))) ≤ c
    apply p.bound
    intro I
    by_cases he : r = s+1
    · subst r
      obtain ⟨hl,hu⟩ := top_range x hx
      apply (next I).bound
      intro w
      apply h
      constructor <;> simp only [note, ↓reduceIte]
      · exact hl
      · exact le_rfl
      · exact hu
      · exact fun _ _ => le_rfl
      exact fun _ ha => pool_top ha x
    apply ih I (by omega) (by rw [add_zero, land_mass, add_comm, (remove_bin x b).1, hx])
    intro w hw
    have live (a : ℝ) (ha : 0 ≤ a) : pool a x ≤ loss a g + w.fund r a := by
      have h1 := hw.live a ha
      rw [pool_land] at h1
      rw [pool_remove a x b, loss]
      linarith only [h1, jump_nn ha (survivors x b) g I]
    apply h
    refine ⟨by simpa [note,he] using hw.avg, ?_, ?_, by simpa [note,he] using live, ?_⟩
    · simpa [note,he] using hw.below.trans (le_max_right (top x) _)
    · simpa [note,he] using max_le (top_range x hx).2 hw.bound
    intro a ha
    simp only [note, ite_eq_right he]
    rcases max_choice (top x) (w.peak r) with e | e <;> rw [e]
    · exact (pool_top ha x).trans (live a ha)
    exact (hw.high a ha).trans (le_add_of_nonneg_left (loss_nn ha g))
  | place x next _ ih =>
    apply (Law.uniform _).bound
    intro i
    apply ih i hrs (by rw [put_mass]; omega)
    intro w hw
    refine h w ⟨hw.avg,hw.below,hw.bound,?_,hw.high⟩
    intro a ha
    refine le_trans ?_ (hw.live a ha)
    rw [pool_put]
    have h1 := u_nn ha zero_le_one
    have h2 := u_nn ha (Nat.cast_nonneg (x i))
    exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right (mul_nonneg h1 h2))
  | mix p next _ ih => exact p.bound fun i => ih i hrs hx h

theorem Start.safe (h : Start n d Q) (hr : 0 < r) (hrs : r ≤ n)
    {f : Book → ℝ} {c : ℝ} (hf : ∀ w, (∀ a, 0 ≤ a → u a (w.peak r) ≤ w.fund r a) →
      n ≤ r*w.finalLoad r → w.finalLoad r ≤ w.peak r → w.peak r ≤ n → f w ≤ c) :
    Q.E f ≤ c := by
  rcases h with h | h <;> exact h.safe hr hrs (by simp) fun w hw =>
    hf w hw.high hw.avg hw.below hw.bound

end
end Bins.Peak
