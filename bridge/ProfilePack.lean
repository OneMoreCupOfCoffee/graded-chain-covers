import ActualLayers
import Types
import LocalFlags

/-!
Transfer two-layer inequalities to arbitrary collections of histograms.
Each histogram contributes its exact multinomial multiplicity. Unselected
words can be discarded because their clipped weights are nonnegative.
-/
namespace History
open Finset Types TwoLayerGap
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {r n : ℕ}

def ranks (rank : P → ℕ) (r : ℕ) (x : LocalFlags.W r P) : Fin r → ℕ :=
  fun j => rank (x.val j)

def onType (h : (Fin r → P) → ℝ) (o b : ℝ) (c : LocalFlags.W r P → ℕ) : ℝ :=
  ((∑ x, (c x : ℝ) * h x.val) - o) / b

theorem score_hist (h : (Fin r → P) → ℝ) (o b : ℝ) (w : Fin n → LocalFlags.W r P) :
    onType h o b (hist w) = wordScore h o b⁻¹ w := by
  unfold onType wordScore
  rw [sum_word w (fun x => h x.val)]
  simp only [nsmul_eq_mul, div_eq_mul_inv]

theorem pack_side (n : ℕ) (rank : P → ℕ) (u : Fin r → ℕ)
    (A : Finset (LocalFlags.W r P → ℕ)) (g : (LocalFlags.W r P → ℕ) → ℝ)
    (ha : ∀ c ∈ A, (∑ x, c x) = n ∧ (fun k => ∑ x, c x * ranks rank r x k) = u ∧
      |g c| ≤ 1) :
    (∑ c ∈ A, (mass c : ℝ) * (1 + g c)) ≤ ∑ w ∈ words n rank u, clip (g (hist w)) := by
  let W := (univ : Finset (Fin n → LocalFlags.W r P)).filter (fun w => hist w ∈ A)
  have sub : W ⊆ words n rank u := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    refine Eq.trans ?_ (ha _ (mem_filter.mp hw).2).2.1
    funext k
    simpa only [wordProfile, ranks, smul_eq_mul] using sum_word w (fun x => ranks rank r x k)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (f := fun w => clip (g (hist w)))
    (fun _ _ _ => TwoLayerGap.nonneg _))
  unfold W
  rw [← sum_fiberwise_eq_sum_filter' univ A hist (fun c => clip (g c))]
  apply le_of_eq
  refine sum_congr rfl fun c hc => ?_
  obtain ⟨lo,hi⟩ := abs_le.mp (ha c hc).2.2
  rw [sum_const, card_hist c (ha c hc).1, nsmul_eq_mul, clip,
    min_eq_right (by linarith only [hi]), max_eq_right (by linarith only [lo])]

/-- The score bound is needed only on the two specified sets of types. -/
theorem pack_types (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (h : (Fin r → P) → ℝ) (hm : Bins.MonoAt j h) (o b : ℝ) (hb : 0 < b)
    (A B : Finset (LocalFlags.W r P → ℕ))
    (ha : ∀ c ∈ A, (∑ x, c x) = n ∧ (fun k => ∑ x, c x * ranks rank r x k) = u ∧
      |onType h o b c| ≤ 1)
    (hd : ∀ c ∈ B, (∑ x, c x) = n ∧ (fun k => ∑ x, c x * ranks rank r x k) = v ∧
      |onType h o b c| ≤ 1) :
    (∑ c ∈ A, (mass c : ℝ) * (1 + onType h o b c)) +
    (∑ c ∈ B, (mass c : ℝ) * (1 - onType h o b c)) ≤ 2 * relaxed r (Fin n → P) := by
  have plus := pack_side n rank u A (onType h o b) ha
  have minus := pack_side n rank v B (fun c => -onType h o b c)
    (fun c hc => by simpa only [abs_neg] using hd c hc)
  simp only [score_hist, ← sub_eq_add_neg] at plus minus
  exact (add_le_add plus minus).trans (clipped_layers n hr j u v hu hv step away _
    (product_score h hm o b⁻¹ (inv_nonneg.mpr hb.le)))

#print axioms score_hist
#print axioms pack_side
#print axioms pack_types
end
end History
