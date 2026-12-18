import TwoWidth
import RoundCut
import ProfilePack

/-!
Threshold a fractional score simultaneously on the two layers.
Histories selected at that threshold are pairwise incompatible.
-/
namespace History
open Finset Types TwoLayerGap
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

theorem select_two {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (step : u j < v j) (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → P) → ℝ) (hm : Bins.MonoAt j H) :
    (∑ x ∈ layer rank u, clip (H x)) + (∑ x ∈ layer rank v, clip (-H x)) ≤
      2 * (twoWidth rank j : ℝ) := by
  obtain ⟨t,ht⟩ := round_cut (layer rank u) (layer rank v) H
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  let A := (layer rank u).filter (fun x => t ≤ clip (H x))
  let B := (layer rank v).filter (fun x => clip (H x) < t)
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    (mem_filter.mp hb).2.not_ge (mem_filter.mp ha).2
  suffices le : (A ∪ B).card ≤ twoWidth rank j by
    rw [card_union_of_disjoint dis] at le
    exact_mod_cast le
  apply two_le rank j u v away
  · exact union_subset_union (filter_subset _ _) (filter_subset _ _)
  intro C chain
  have eq {a b : Fin r → P} {s : Fin r → ℕ} (ha : a ∈ layer rank s)
      (hb : b ∈ layer rank s) (xa : ∀ k, a k ∈ C) (xb : ∀ k, b k ∈ C) : a = b := by
    funext k
    exact equal_on_chain hr (chain _ (xa k) _ (xb k))
      (((mem_layer.mp ha).2 k).trans ((mem_layer.mp hb).2 k).symm)
  have cross {a b : Fin r → P} (ha : a ∈ A) (hb : b ∈ B)
      (xa : ∀ k, a k ∈ C) (xb : ∀ k, b k ∈ C) : False := by
    obtain ⟨ma,ta⟩ := mem_filter.mp ha
    obtain ⟨mb,tb⟩ := mem_filter.mp hb
    have ra := (mem_layer.mp ma).2
    have rb := (mem_layer.mp mb).2
    have le : H a ≤ H b := by
      apply hm
      · intro k hk
        exact equal_on_chain hr (chain _ (xa k) _ (xb k))
          ((ra k).trans ((away k hk).trans (rb k).symm))
      · rcases chain _ (xa j) _ (xb j) with ab | ba
        · exact ab
        · have h := hr.monotone ba
          rw [rb,ra] at h
          exact (step.not_ge h).elim
    have inc : clip (H a) ≤ clip (H b) := max_le_max le_rfl
      (min_le_min le_rfl (add_le_add le_rfl le))
    exact tb.not_ge (ta.trans inc)
  intro a ha b hb xa xb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact eq (mem_filter.mp ha).1 (mem_filter.mp hb).1 xa xb
  · exact (cross ha hb xa xb).elim
  · exact (cross hb ha xb xa).elim
  · exact eq (mem_filter.mp ha).1 (mem_filter.mp hb).1 xa xb

theorem clipped_two (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → Fin n → P) → ℝ) (hm : Bins.MonoAt j H) :
    (∑ w ∈ words n rank u, clip (H (transposeWord w))) +
    (∑ w ∈ words n rank v, clip (-H (transposeWord w))) ≤
      2 * (twoWidth (totalRank n rank) j : ℝ) := by
  rw [← layer_sum_eq_words n rank hu (fun x => clip (H x)),
      ← layer_sum_eq_words n rank hv (fun x => clip (-H x))]
  exact select_two (totalRank_strict n hr) j u v step away H hm

theorem pack_two (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (h : (Fin r → P) → ℝ) (hm : Bins.MonoAt j h) (o b : ℝ) (hb : 0 < b)
    (A B : Finset (LocalFlags.W r P → ℕ))
    (ha : ∀ c ∈ A, (∑ x, c x) = n ∧ (fun k => ∑ x, c x * ranks rank r x k) = u ∧
      |onType h o b c| ≤ 1)
    (hd : ∀ c ∈ B, (∑ x, c x) = n ∧ (fun k => ∑ x, c x * ranks rank r x k) = v ∧
      |onType h o b c| ≤ 1) :
    (∑ c ∈ A, (mass c : ℝ) * (1 + onType h o b c)) +
    (∑ c ∈ B, (mass c : ℝ) * (1 - onType h o b c)) ≤ 2 * (twoWidth (totalRank n rank) j : ℝ) := by
  have plus := pack_side n rank u A (onType h o b) ha
  have minus := pack_side n rank v B (fun c => -onType h o b c)
    (fun c hc => by simpa only [abs_neg] using hd c hc)
  simp only [score_hist, ← sub_eq_add_neg] at plus minus
  exact (add_le_add plus minus).trans (clipped_two n hr j u v hu hv step away _
    (product_score h hm o b⁻¹ (inv_nonneg.mpr hb.le)))


#print axioms select_two
#print axioms clipped_two
#print axioms pack_two
end History
