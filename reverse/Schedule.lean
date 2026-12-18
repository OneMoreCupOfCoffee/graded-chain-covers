import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Uniform assignment of slots to distinct rows. The first group is
prescribed, the second is observed and the last is discarded.
Both restrictions are exact finite sums.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

variable {J β K : Type} [Fintype J] [Fintype β] [Fintype K]

def available (g : J ↪ β) : Finset β := univ \ univ.image g

theorem available_mem (g : J ↪ β) (x : β) :
    x ∈ available g ↔ x ∈ (Set.range g)ᶜ := by
  simp [available,Set.mem_range]

theorem available_card (g : J ↪ β) :
    (available g).card = Fintype.card β - Fintype.card J := by
  rw [available,card_sdiff_of_subset (subset_univ _),card_image_of_injective _ g.injective,
    card_univ,card_univ]

def splitRows (J K β : Type) [Fintype J] [Fintype β] :
    ((J ⊕ K) ↪ β) ≃ (Σ g : J ↪ β, K ↪ ↥(available g)) :=
  Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted.trans <|
    Equiv.sigmaCongrRight fun g =>
      Equiv.embeddingCongr (Equiv.refl K)
        (Equiv.subtypeEquivRight fun x => (available_mem g x).symm)

theorem split_sum (f : (J → β) → (K → β) → ℝ) :
    (∑ σ : (J ⊕ K) ↪ β, f (fun j => σ (.inl j)) (fun k => σ (.inr k))) =
      ∑ g : J ↪ β, ∑ e : K ↪ ↥(available g), f g (fun k => (e k).val) := by
  rw [← Fintype.sum_sigma' (fun (g : J ↪ β) (e : K ↪ ↥(available g)) =>
    f g (fun k => (e k).val))]
  apply Fintype.sum_equiv (splitRows J K β)
  intro σ
  rfl

theorem first_sum (K : Type) [Fintype K] (f : (J → β) → ℝ) :
    (∑ σ : (J ⊕ K) ↪ β, f (fun j => σ (.inl j))) =
      (((Fintype.card β - Fintype.card J).descFactorial (Fintype.card K) : ℕ) : ℝ) *
        (∑ g : J ↪ β, f g) := by
  rw [split_sum (fun l (_ : K → β) => f l),mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_coe,
    available_card,nsmul_eq_mul]

theorem rows_card (g : J ↪ β) (K : Type) [Fintype K] :
    (Fintype.card ((J ⊕ K) ↪ β) : ℝ) =
      (Fintype.card (J ↪ β) : ℝ) * (Fintype.card (K ↪ ↥(available g)) : ℝ) := by
  have h := first_sum K (fun _ : J → β => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  rw [h,mul_comm,Fintype.card_embedding_eq (α:=K),Fintype.card_coe,available_card]

theorem agree_sum (g : J ↪ β) (f : (K → β) → ℝ) :
    (∑ σ : (J ⊕ K) ↪ β, if (∀ j, σ (.inl j) = g j) then
      f (fun k => σ (.inr k)) else 0) =
      ∑ e : K ↪ ↥(available g), f (fun k => (e k).val) := by
  rw [split_sum (fun l k => if (∀ j, l j = g j) then f k else 0)]
  rw [sum_eq_single g]
  · simp
  · intro h _ ne
    have diff : ¬ ∀ j, h j = g j := fun eq => ne (DFunLike.ext _ _ eq)
    simp [diff]
  simp

/-- The number of fillings of K does not depend on how J was filled. -/
theorem first_average (K : Type) [Fintype K]
    (rows : Fintype.card J + Fintype.card K ≤ Fintype.card β)
    (f : (J → β) → ℝ) :
    (∑ σ : (J ⊕ K) ↪ β, f (fun j => σ (.inl j))) /
      Fintype.card ((J ⊕ K) ↪ β) = (∑ g : J ↪ β, f g) / Fintype.card (J ↪ β) := by
  have h := first_sum K (fun _ : J → β => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have pos : 0 < (Fintype.card β - Fintype.card J).descFactorial (Fintype.card K) :=
    Nat.descFactorial_pos.mpr (by omega)
  rw [first_sum K f,h]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr pos.ne')

/-- The prescribed-current agreement mass is kept on the left. After
extracting it, the traversed slots are uniform injections into precisely
the unused rows. No independence between traversed slots is assumed. -/
theorem schedule_average (p q : ℕ) (g : J ↪ β)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) (f : (Fin p → β) → ℝ) :
    (∑ σ : (J ⊕ (Fin p ⊕ Fin q)) ↪ β, if (∀ j, σ (.inl j) = g j) then
      f (fun i => σ (.inr (.inl i))) else 0) /
      Fintype.card ((J ⊕ (Fin p ⊕ Fin q)) ↪ β) =
      (1 / (Fintype.card (J ↪ β) : ℝ)) *
        ((∑ τ : Fin p ↪ ↥(available g), f (fun i => (τ i).val)) /
          Fintype.card (Fin p ↪ ↥(available g))) := by
  have enough : Fintype.card (Fin p) + Fintype.card (Fin q) ≤ Fintype.card ↥(available g) := by
    rw [Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,available_card]
    omega
  rw [agree_sum g (fun z : Fin p ⊕ Fin q → β => f (fun i => z (.inl i))),
    rows_card g (Fin p ⊕ Fin q),div_mul_eq_div_div_swap,one_div_mul_eq_div]
  exact congrArg (fun z : ℝ => z / Fintype.card (J ↪ β))
    (first_average (Fin q) enough (fun v => f (fun i => (v i).val)))

theorem schedule_conflict (p q : ℕ) (g : J → β) (bad : ¬ Function.Injective g)
    (f : (Fin p → β) → ℝ) :
    (∑ σ : (J ⊕ (Fin p ⊕ Fin q)) ↪ β, if (∀ j, σ (.inl j) = g j) then
      f (fun i => σ (.inr (.inl i))) else 0) /
      Fintype.card ((J ⊕ (Fin p ⊕ Fin q)) ↪ β) = 0 := by
  rw [sum_eq_zero,zero_div]
  intro σ _
  apply ite_eq_right
  intro agree
  apply bad
  intro i j eq
  exact Sum.inl.inj (σ.injective ((agree i).trans (eq.trans (agree j).symm)))

theorem schedule_probability (p q : ℕ) (g : J ↪ β)
    (rows : Fintype.card J + p + q ≤ Fintype.card β) :
    (∑ σ : (J ⊕ (Fin p ⊕ Fin q)) ↪ β, if (∀ j, σ (.inl j) = g j) then
      (1 : ℝ) else 0) / Fintype.card ((J ⊕ (Fin p ⊕ Fin q)) ↪ β) =
      1 / (Fintype.card (J ↪ β) : ℝ) := by
  have pos : 0 < Fintype.card (Fin p ↪ ↥(available g)) := by
    rw [Fintype.card_embedding_eq,Fintype.card_coe,available_card,Fintype.card_fin]
    exact Nat.descFactorial_pos.mpr (by omega)
  rw [schedule_average p q g rows (fun _ => 1),
    sum_const,card_univ,nsmul_eq_mul,mul_one,div_self (Nat.cast_ne_zero.mpr pos.ne'),mul_one]

#print axioms available_mem
#print axioms available_card
#print axioms splitRows
#print axioms split_sum
#print axioms first_sum
#print axioms rows_card
#print axioms agree_sum
#print axioms first_average
#print axioms schedule_average
#print axioms schedule_conflict
#print axioms schedule_probability
end
end Reversal
