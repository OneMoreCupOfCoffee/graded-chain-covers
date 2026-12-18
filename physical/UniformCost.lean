import Envelope
import Recurrence

/-! Two applications of the finite inequality suffice. A coarse
contraction gives a uniform bound even for the tagged problem.
A finer one recovers a ratio of one. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] {r : ℕ}

variable [Fintype P] [Fintype X]

def peak (rank : P → ℕ) (r : ℕ) (X : Type) [Fintype X] :=
  History.largest r (total rank (X:=X))

def ratio (rank : P → ℕ) (r : ℕ) (X : Type) [Fintype X] :=
  (allCost P X r:ℝ) / peak rank r X

theorem crude (P X : Type) [PartialOrder P] [Fintype P] [Fintype X] (r : ℕ) :
    allCost P X r ≤ Fintype.card (W r P) ^ Fintype.card X := by
  let piece (y : X → W r P) := univ.image (tagged y)
  have valid : supports (fun _ => True) (univ.image piece) := by
    constructor
    · intro C hC f hf g hg
      obtain ⟨z,_,rfl⟩ := mem_image.mp hC
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      rcases le_total i j with h|h
      · exact Or.inl (fun x => ⟨h,(z x).property h⟩)
      exact Or.inr (fun x => ⟨h,(z x).property h⟩)
    exact fun z _ => ⟨piece z,mem_image_of_mem piece (mem_univ z),
      fun j => mem_image_of_mem _ (mem_univ j)⟩
  exact valid.bound.trans (card_image_le.trans_eq (card_univ.trans Fintype.card_fun))

def contracts (rank : P → ℕ) (r : ℕ) (e : ℝ) :=
  ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
    0 < peak rank r X ∧ ∃ (Z : Type) (_ : Fintype Z),
      Fintype.card Z < Fintype.card X ∧ ratio rank r X ≤ 1+4*e+e*ratio rank r Z

theorem uniform {rank : P → ℕ} (h : contracts rank r (1/2)) :
    ∃ C : ℝ, 6 ≤ C ∧ ∀ (Y : Type) [Fintype Y], ratio rank r Y ≤ C := by
  obtain ⟨N,step⟩ := h
  let C := (6:ℝ) + ((Fintype.card (W r P) : ℝ)+1)^N
  have six : 6 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,six,?_⟩
  have aux (n : ℕ) : ∀ (Y : Type) [Fintype Y], Fintype.card Y = n → ratio rank r Y ≤ C := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro Y _ eq
      by_cases high : N ≤ Fintype.card Y
      · obtain ⟨_,Z,_,lt,le⟩ := step Y high
        have sub := ih _ (lt.trans_eq eq) Z rfl
        linarith
      have size : (allCost P Y r : ℝ) ≤ ((Fintype.card (W r P) : ℝ)+1)^N := by
        have a : (allCost P Y r : ℝ) ≤ (Fintype.card (W r P) : ℝ)^Fintype.card Y := by
          exact_mod_cast crude P Y r
        apply a.trans
        refine (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _).trans ?_
        exact pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) (le_of_not_ge high)
      unfold ratio
      by_cases zero : peak rank r Y = 0
      · rw [zero,Nat.cast_zero,div_zero]
        linarith
      refine (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr zero)).trans ?_
      exact size.trans (le_add_of_nonneg_left (by norm_num))
  exact fun Y _ => aux _ Y rfl

#print axioms crude
#print axioms uniform
end
end Tickets.Deck.Space
