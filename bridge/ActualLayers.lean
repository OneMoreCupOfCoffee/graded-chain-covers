import WordCounts
import TwoLayerGap

/-!
Transpose product flags to words of weak flags. A strictly increasing
rank profile forces strictness in the product even when individual
letters repeat entries. Every sum, including both signed first moments
and both fourth moments, therefore counts exactly the corresponding
words. Take the infimum only after the inequality holds for each cover.
-/
namespace History
open FlagWords Finset
open scoped Classical
noncomputable section
universe u v
variable {P : Type u} [PartialOrder P] {r n : ℕ}

def transposeWord (w : Fin n → WeakFlag r P) : Fin r → Fin n → P :=
  fun k i => (w i).val k

def wordScore (h : (Fin r → P) → ℝ) (c z : ℝ) (w : Fin n → WeakFlag r P) : ℝ :=
  ((∑ i, h (w i).val) - c) * z

variable [Fintype P]

def words (n : ℕ) (rank : P → ℕ) (u : Fin r → ℕ) : Finset (Fin n → WeakFlag r P) :=
  univ.filter fun w => wordProfile rank w = u

theorem words_card (n : ℕ) (rank : P → ℕ) (u : Fin r → ℕ) :
    (words n rank u).card = coefficient n rank u := rfl

theorem layer_sum_eq_words {M : Type v} [AddCommMonoid M] (n : ℕ) (rank : P → ℕ)
    {u : Fin r → ℕ} (hu : StrictMono u) (H : (Fin r → Fin n → P) → M) :
    (∑ x ∈ layer (totalRank n rank) u, H x) =
    ∑ w ∈ words n rank u, H (transposeWord w) := by
  let e := wordEquiv r n P
  refine sum_bij'
    (fun x hx => e ⟨x,(mem_layer.mp hx).1.monotone⟩)
    (fun w _ => (e.symm w).val) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,funext (mem_layer.mp hx).2⟩
  · intro w hw
    have prof : ∀ j, totalRank n rank ((e.symm w).val j) = u j :=
      fun j => congrFun (mem_filter.mp hw).2 j
    refine mem_layer.mpr ⟨?_,prof⟩
    intro i j lt
    apply lt_of_le_of_ne ((e.symm w).property lt.le)
    intro eq
    exact (hu lt).ne ((prof i).symm.trans ((congrArg (totalRank n rank) eq).trans (prof j)))

theorem layer_filter_eq_words (n : ℕ) (rank : P → ℕ) {u : Fin r → ℕ} (hu : StrictMono u)
    (test : (Fin r → Fin n → P) → Prop) [DecidablePred test] :
    ((layer (totalRank n rank) u).filter test).card =
    ((words n rank u).filter (fun w => test (transposeWord w))).card := by
  rw [card_filter,card_filter]
  exact layer_sum_eq_words n rank hu (fun x => if test x then 1 else 0)

/-- Any score monotone in the chosen cut can be used on the actual
word layers. The profiles need agree only away from the chosen cut. -/
theorem weighted_layers (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → Fin n → P) → ℝ) (hm : Bins.MonoAt j H) {t : ℝ} (ht : 0 ≤ t) :
    (coefficient n rank u : ℝ) + coefficient n rank v +
      t * ((∑ w ∈ words n rank u, H (transposeWord w)) -
            ∑ w ∈ words n rank v, H (transposeWord w)) -
      t^4 * ((∑ w ∈ words n rank u, H (transposeWord w) ^ 4) +
              ∑ w ∈ words n rank v, H (transposeWord w) ^ 4) ≤
      2 * relaxed r (Fin n → P) := by
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mp
  apply le_csInf ⟨_,min_mem⟩
  rintro _ ⟨_,w,hf,rfl⟩
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mpr
  have both := TwoLayerGap.rank_layers hf (totalRank_strict n hr) j u v step away
    (layer (totalRank n rank) u) (layer (totalRank n rank) v)
    (fun _ hx => mem_layer.mp hx) (fun _ hy => mem_layer.mp hy) H hm ht
  rw [layer_card_eq_coefficient n rank hu,layer_card_eq_coefficient n rank hv,
      layer_sum_eq_words n rank hu H,layer_sum_eq_words n rank hv H,
      layer_sum_eq_words n rank hu (fun x => H x ^ 4),
      layer_sum_eq_words n rank hv (fun x => H x ^ 4)] at both
  exact both

/-- Score a word by adding a single-letter statistic, subtracting a
common center, and multiplying by a nonnegative constant. -/
theorem actual_layers (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (h : (Fin r → P) → ℝ) (hm : Bins.MonoAt j h)
    (c z : ℝ) (hz : 0 ≤ z) {t : ℝ} (ht : 0 ≤ t) :
    (coefficient n rank u : ℝ) + coefficient n rank v +
      t * ((∑ w ∈ words n rank u, wordScore h c z w) -
            ∑ w ∈ words n rank v, wordScore h c z w) -
      t^4 * ((∑ w ∈ words n rank u, wordScore h c z w ^ 4) +
              ∑ w ∈ words n rank v, wordScore h c z w ^ 4) ≤
      2 * relaxed r (Fin n → P) :=
  weighted_layers n hr j u v hu hv step away _ (TwoLayerGap.product_score h hm c z hz) ht


open TwoLayerGap

/-- Before estimating any moments, a chain pays at most two for the
clipped scores. This works for arbitrary values of H on the two layers. -/
theorem clipped_layers (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → Fin n → P) → ℝ) (hm : Bins.MonoAt j H) :
    (∑ w ∈ words n rank u, clip (H (transposeWord w))) +
    (∑ w ∈ words n rank v, clip (-H (transposeWord w))) ≤ 2 * relaxed r (Fin n → P) := by
  rw [← layer_sum_eq_words n rank hu (fun x => clip (H x)),
      ← layer_sum_eq_words n rank hv (fun x => clip (-H x))]
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mp
  apply le_csInf ⟨_,min_mem⟩
  rintro _ ⟨F,w,hf,rfl⟩
  apply (div_le_iff₀' (show (0 : ℝ) < 2 by norm_num)).mpr
  let A := layer (totalRank n rank) u
  let B := layer (totalRank n rank) v
  let : DecidableEq (Fin n → P) := fun a b => Classical.propDecidable (a = b)
  let hit := fun (x : Fin r → Fin n → P) (i : ↥F) => ∀ k, x k ∈ i.val
  have both := add_le_add (pay A H 1 w hit (fun x hx => hf.2.2 x (mem_layer.mp hx).1))
    (pay B (fun x => -H x) 1 w hit (fun x hx => hf.2.2 x (mem_layer.mp hx).1))
  rw [← sum_add_distrib] at both
  have first : (∑ x ∈ A, clip (H x)) + (∑ x ∈ B, clip (-H x)) =
      (∑ x ∈ A, clip (1 * H x)) + (∑ x ∈ B, clip (1 * -H x)) := by simp only [one_mul]
  refine le_trans first.le (both.trans ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_add,mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hf.2.1 i)
  apply joint_cap _ _ H (fun x => -H x) zero_le_one
  · intro x hx y hy
    exact unique_layer hf (totalRank_strict n hr) u A (fun _ h => mem_layer.mp h)
      i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro x hx y hy
    exact unique_layer hf (totalRank_strict n hr) v B (fun _ h => mem_layer.mp h)
      i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro x hx y hy
    obtain ⟨xa,xi⟩ := mem_filter.mp hx
    obtain ⟨yb,yi⟩ := mem_filter.mp hy
    have cmp (k) := hf.1 i _ (xi k) _ (yi k)
    have xu := (mem_layer.mp xa).2
    have yv := (mem_layer.mp yb).2
    rw [← sub_eq_add_neg,sub_nonpos]
    apply hm
    · intro k hk
      exact equal_on_chain (totalRank_strict n hr) (cmp k)
        ((xu k).trans ((away k hk).trans (yv k).symm))
    · rcases cmp j with le | le
      · exact le
      · have wrong := (totalRank_strict n hr).monotone le
        rw [xu,yv] at wrong
        exact (step.not_ge wrong).elim

/-- Only the score bounds on words are needed. No fourth moment occurs. -/
theorem bounded_words (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → Fin n → P) → ℝ) (hm : Bins.MonoAt j H)
    (hb : ∀ w, -1 ≤ H (transposeWord w) ∧ H (transposeWord w) ≤ 1) :
    (coefficient n rank u : ℝ) + coefficient n rank v +
      (∑ w ∈ words n rank u, H (transposeWord w)) -
      (∑ w ∈ words n rank v, H (transposeWord w)) ≤ 2 * relaxed r (Fin n → P) := by
  have both := clipped_layers n hr j u v hu hv step away H hm
  have plus (w) : clip (H (transposeWord w)) = 1 + H (transposeWord w) := by
    rw [clip,min_eq_right (by linarith only [(hb w).2]),max_eq_right (by linarith only [(hb w).1])]
  have minus (w) : clip (-H (transposeWord w)) = 1 - H (transposeWord w) := by
    rw [clip,min_eq_right (by linarith only [(hb w).1]),max_eq_right (by linarith only [(hb w).2]),
        sub_eq_add_neg]
  simp only [plus,minus,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    words_card] at both
  linarith only [both]

theorem bounded_layers (n : ℕ) {rank : P → ℕ} (hr : StrictMono rank) (j : Fin r)
    (u v : Fin r → ℕ) (hu : StrictMono u) (hv : StrictMono v) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (H : (Fin r → Fin n → P) → ℝ) (hm : Bins.MonoAt j H)
    (hb : ∀ x, -1 ≤ H x ∧ H x ≤ 1) :
    (coefficient n rank u : ℝ) + coefficient n rank v +
      (∑ w ∈ words n rank u, H (transposeWord w)) -
      (∑ w ∈ words n rank v, H (transposeWord w)) ≤ 2 * relaxed r (Fin n → P) :=
  bounded_words n hr j u v hu hv step away H hm (fun w => hb (transposeWord w))

#print axioms clipped_layers
#print axioms bounded_words
#print axioms bounded_layers

#print axioms words_card
#print axioms layer_sum_eq_words
#print axioms layer_filter_eq_words
#print axioms weighted_layers
#print axioms actual_layers
end
end History
