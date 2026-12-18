import SharedLaw

/-!
The outcome of every ordinary slot is a subset of physical sites.
A current slot singles out the peak of its prescribed piece. Another
slot accepts every peak with the requested endpoint. Neither operation
changes the probability of any individual draw.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section

variable {X W M J D S β : Type} [DecidableEq X] {p q : ℕ}

def fibre (U : Finset (Finset X)) (f : Finset X → Finset X) (v : Finset X) :=
  U.filter (fun o => f o = v)

def choices (peaks : Slot J p q → Finset (Finset X)) (current : J → Finset X)
    (visible : (Fin p ⊕ Fin q) → Finset X → Finset X)
    (target : (Fin p ⊕ Fin q) → Finset X) : Slot J p q → Finset (Finset X) :=
  Sum.elim (fun j => {current j})
    (fun i => fibre (peaks (.inr i)) (visible i) (target i))

def tail (e : Ends p q β D S) : (Fin p ⊕ Fin q) → β → Endpoint D S :=
  Sum.elim e.moved e.kept

structure Align (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S)
    (peaks : Slot J p q → Finset (Finset X)) (current : J → Finset X)
    (visible : (Fin p ⊕ Fin q) → Finset X → Finset X)
    (target : (Fin p ⊕ Fin q) → Finset X) : Prop where
  mem : ∀ j, current j ∈ peaks (.inl j)
  count : ∀ j, r.pieces j = (peaks (.inl j)).card
  rate : ∀ k, let i : Slot J p q := .inr k
              (tail e k (σ i)).prob (w i).1 (w i).2 =
                ((fibre (peaks i) (visible k) (target k)).card : ℝ) / (peaks i).card

namespace Align
variable {r : Frame M J X W p q} {e : Ends p q β D S}
  {σ : RowMap J β p q} {w : Slot J p q → D × S}
  {peaks : Slot J p q → Finset (Finset X)} {current : J → Finset X}
  {visible : (Fin p ⊕ Fin q) → Finset X → Finset X}
  {target : (Fin p ⊕ Fin q) → Finset X}
  (h : Align r e σ w peaks current visible target)
include h

theorem subset (i : Slot J p q) : choices peaks current visible target i ⊆ peaks i := by
  cases i with
  | inl j => exact singleton_subset_iff.mpr (h.mem j)
  | inr k => exact filter_subset _ _

theorem exact_mass (y : X → W) (i : Slot J p q) :
    paths r e σ w y i = ∑ _ ∈ choices peaks current visible target i, (1:ℝ) / (peaks i).card := by
  cases i with
  | inl j =>
    simp only [paths,Box.chance,Sum.elim_inl,Sum.elim_inr,choices,sum_singleton,h.count]
  | inr k =>
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    cases k with
    | inl l => exact h.rate (.inl l)
    | inr l => exact h.rate (.inr l)

theorem enough (y : X → W) (i : Slot J p q) :
    paths r e σ w y i ≤ ∑ _ ∈ choices peaks current visible target i, (1:ℝ) / (peaks i).card :=
  (h.exact_mass y i).le

#print axioms subset
#print axioms exact_mass
#print axioms enough
end Align
end
end Reversal.Piece
