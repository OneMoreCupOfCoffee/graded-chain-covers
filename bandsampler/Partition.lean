import Rise

/-! The paths give chain pieces on one side, indexed by their peak.
The order may be reversed on the opposite side. -/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section
variable {L : ℕ → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
variable {S Z : Type} [Fintype S] [Preorder Z] {n : ℕ}

structure Partition (S : Type) [Fintype S] (n : ℕ) (F : ∀ i, L i → Z) where
  owner : S → ∀ i, L i → L n
  side : S → L n → L 0
  peak : ∀ s x, owner s n x = x
  inj : ∀ s i, i ≤ n → Function.Injective (owner s i)
  nested : ∀ s i j, i ≤ j → j ≤ n → ∀ x y, owner s i x = owner s j y → F i x ≤ F j y
  bounds : ∀ s i, i ≤ n → ∀ x, F 0 (side s (owner s i x)) ≤ F i x
  linked : ∀ s i, i < n → ∀ x, ∃ y, owner s i x = owner s (i+1) y
  balanced : ∀ e, Rounded (Fintype.card S * Fintype.card (L n)) (Fintype.card (L 0))
    (∑ s, ∑ x, if side s x = e then 1 else 0)

variable (F : ∀ i, L i → Z) (K : Steps L)
  (supported : ∀ i < n, ∀ x y, 0 < (K i).k x y → F i y ≤ F (i+1) x)

include supported

theorem encloses (i : ℕ) (h : i ≤ n) (x : L i) (e : L 0)
    (pos : 0 < (toEnd K i).k x e) : F 0 e ≤ F i x := by
  induction i with
  | zero =>
    by_cases he : x = e
    · rw [he]
    simp [toEnd,Kernel.id,he] at pos
  | succ i ih =>
    have somey : ∃ y, 0 < (K i).k x y * (toEnd K i).k y e := by
      by_contra! no
      rw [toEnd] at pos
      exact pos.not_ge (sum_nonpos fun y _ => no y)
    obtain ⟨y,hy⟩ := somey
    exact (ih (Nat.le_of_succ_le h) y (pos_of_mul_pos_right hy ((K i).nn _ _))).trans
      (supported i h x y (pos_of_mul_pos_left hy ((toEnd K i).nn _ _)))

theorem partition (S : Type) [Fintype S]
    (le : ∀ i < n, Fintype.card (L i) ≤ Fintype.card (L (i+1))) :
    Nonempty (Partition S n F) := by
  obtain ⟨g,ok,full,_,balance⟩ := endpoints K S n le
  obtain ⟨r,inv⟩ := parent g full
  refine ⟨⟨rise r,fun s => finish g s n,rise_peak r,rise_injective g r inv,?_,?_,?_,balance⟩⟩
  · intro s i j hij hj
    induction hij using Nat.decreasingInduction with
    | self =>
      intro x y h
      rw [rise_injective g r inv s j hj h]
    | of_succ i h ih =>
      intro x y he
      have hi : i < n := h.trans_le hj
      have good := ok ⟨i,hi⟩ s (r ⟨i,hi⟩ s x)
      rw [inv] at good
      rw [rise_step r s hi] at he
      exact (supported i hi _ x good).trans (ih _ y he)
  · intro s i hi x
    rw [rise_finish g r inv s i hi]
    exact encloses F K supported i hi x _ (follows K ok s i hi x)
  · intro s i hi x
    exact ⟨_,rise_step r s hi x⟩

#print axioms encloses
#print axioms partition
end
end BandSampler
