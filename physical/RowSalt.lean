import RowSaltCount
import RowSaltPlan

/-!
A single choice of row labels bounds the weight of all collisions at
once. The weight is fixed before choosing the labels. The exact average
is available even for signed weights. For nonnegative weights we also
obtain the bound by the number of pairs divided by the number of rows.
-/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K b m w : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  [Fintype X] [Nonempty β] [Nonempty S] [AddCommGroup H]

def collisionMass (B : Space A X β S H K) (weight : (X → W r P) → ℝ) :=
  ∑ y ∈ univ.filter (fun y => ¬ B.distinctRows y), weight y

namespace Prepared
variable [Fintype β] [Fintype S] {B : Space A X β S H K}
  (h : B.Prepared b m w ℓ) (weight : (X → W r P) → ℝ)
include h

theorem all_shifts :
    (∑ s : Fin r → β, (B.relabel (RowSalt.rename s)).collisionMass weight) =
      ((Fintype.card β ^ r - (Fintype.card β).descFactorial r : ℕ) : ℝ) *
        ∑ y, weight y := by
  simp only [collisionMass,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_filter]
  let x : Fin r → β := fun j => (B.decoded y j).1
  have eq : (univ.filter (fun s : Fin r → β =>
      ¬ (B.relabel (RowSalt.rename s)).distinctRows y)) =
      univ.filter (fun s : Fin r → β =>
        ¬ Function.Injective (fun j => RowSalt.rename s j (x j))) := by
    ext s
    rw [mem_filter,mem_filter,B.relabel_distinct _ h.onto]
  rw [eq,sum_const,nsmul_eq_mul,RowSalt.count]

theorem average :
    mean (fun s : Fin r → β => (B.relabel (RowSalt.rename s)).collisionMass weight) =
      RowSalt.fraction (Fintype.card β) r * ∑ y, weight y := by
  rw [mean,h.all_shifts weight,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    RowSalt.fraction,div_mul_eq_mul_div]

theorem exact_collision :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (B.relabel π).collisionMass weight ≤
        RowSalt.fraction (Fintype.card β) r * ∑ y, weight y := by
  let f := fun s : Fin r → β => (B.relabel (RowSalt.rename s)).collisionMass weight
  obtain ⟨s,_,minimizes⟩ := exists_min_image univ f univ_nonempty
  refine ⟨RowSalt.rename s,h.relabel _,?_⟩
  rw [← h.average weight]
  exact (mean_const (A := Fin r → β) (f s)).symm.le.trans
    (mean_le (fun t => minimizes t (mem_univ t)))

theorem pair_collision (nn : ∀ y, 0 ≤ weight y) :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (B.relabel π).collisionMass weight ≤
        (r.choose 2:ℝ) / Fintype.card β * ∑ y, weight y := by
  obtain ⟨π,hπ,cost⟩ := h.exact_collision weight
  exact ⟨π,hπ,cost.trans (mul_le_mul_of_nonneg_right
    (RowSalt.fraction_le Fintype.card_pos r) (sum_nonneg fun y _ => nn y))⟩

theorem sparse_collision (nn : ∀ y, 0 ≤ weight y) :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (B.relabel π).collisionMass weight ≤
        (r:ℝ)^2 / Fintype.card β * ∑ y, weight y := by
  obtain ⟨π,hπ,cost⟩ := h.exact_collision weight
  exact ⟨π,hπ,cost.trans (mul_le_mul_of_nonneg_right
    (RowSalt.coarse Fintype.card_pos r) (sum_nonneg fun y _ => nn y))⟩

/-- The pair bound can also be read as an existence statement
whose conclusion explicitly identifies the data left fixed. -/
theorem fixed_scores (nn : ∀ y, 0 ≤ weight y) :
    ∃ C : Space A X β S H K, C.Prepared b m w ℓ ∧
      C.row = B.row ∧ C.mark = B.mark ∧ C.span = B.span ∧ C.level = B.level ∧
      C.table = B.table ∧ C.experiment.plan.layer = B.experiment.plan.layer ∧
      (∀ y, C.experiment.plan.scoreOf y = B.experiment.plan.scoreOf y) ∧
      (∀ y j, (C.decoded y j).2 = (B.decoded y j).2) ∧
      C.collisionMass weight ≤ (r.choose 2:ℝ) / Fintype.card β * ∑ y, weight y := by
  obtain ⟨π,hπ,cost⟩ := h.pair_collision weight nn
  refine ⟨B.relabel π,hπ,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,?_,cost⟩
  intro y j
  rw [B.relabel_decoded π h.onto]

/-- Multiple indices may carry the same word. Charge each index at
its own price before choosing the common relabelling. -/
theorem weighted_index {I : Type} [Fintype I] (g : I → X → W r P) (price : I → ℝ) :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (∑ i ∈ univ.filter (fun i => ¬ (B.relabel π).distinctRows (g i)), price i) ≤
        RowSalt.fraction (Fintype.card β) r * ∑ i, price i := by
  let charge (y : X → W r P) := ∑ i, if g i = y then price i else 0
  have total : (∑ y, charge y) = ∑ i, price i := by
    unfold charge
    rw [sum_comm]
    simp
  obtain ⟨π,hπ,cost⟩ := h.exact_collision charge
  have same : (B.relabel π).collisionMass charge =
      ∑ i ∈ univ.filter (fun i => ¬ (B.relabel π).distinctRows (g i)), price i := by
    unfold collisionMass charge
    rw [sum_comm]
    simp only [sum_ite_eq,mem_filter,mem_univ,true_and]
    rw [sum_filter]
  refine ⟨π,hπ,?_⟩
  rw [← same,← total]
  exact cost

theorem sparse_index {I : Type} [Fintype I] (g : I → X → W r P) :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      ((univ.filter (fun i => ¬ (B.relabel π).distinctRows (g i))).card : ℝ) ≤
        RowSalt.fraction (Fintype.card β) r * Fintype.card I := by
  obtain ⟨π,hπ,cost⟩ := h.weighted_index g (fun _ => 1)
  refine ⟨π,hπ,?_⟩
  simpa only [sum_const,nsmul_eq_mul,mul_one,card_univ] using cost

#print axioms weighted_index
#print axioms sparse_index
#print axioms all_shifts
#print axioms average
#print axioms exact_collision
#print axioms pair_collision
#print axioms sparse_collision
#print axioms fixed_scores
end Prepared
end
end Tickets.Deck.Space
