import HashOnly
import RestrictFamily

/-! Charge collisions as a fraction of the smaller tagged cover,
with one copy per frozen marker word. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords Dasef.Joint
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K L b m w : ℕ} {A : Deck rank r}
  [Fintype X] [Fintype β] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B : Space A X β S H K} {ℓ : Fin r → ℤ} {ε e κ : ℝ}

theorem Prepared.repair (h : B.Prepared b m w ℓ) (y : X → W r P)
    (F : Finset (Finset (B.Rest → Fin r × P))) (chains : ∀ C ∈ F, Chain C)
    (cover : ∀ z : B.Rest → W r P, ∃ C ∈ F, ∀ j, (fun x => (j,(z x).val j)) ∈ C) :
    ∃ (π : Fin r → Equiv.Perm β) (U : Finset (Finset (X → Fin r × P))),
      (B.relabel π).Prepared b m w ℓ ∧
      (U.card:ℝ) ≤ RowSalt.fraction (Fintype.card β) r *
        (Fintype.card (W r P):ℝ)^(r*Fintype.card H*m) * F.card ∧
      (∀ C ∈ U, Chain C) ∧ ∀ z : X → W r P, ¬(B.relabel π).distinctRows z →
        ∃ C ∈ U, ∀ j, (fun x => (j,(z x).val j)) ∈ C := by
  obtain ⟨π,prep,cost⟩ := h.sparse_index (B.fill y)
  let M := univ.filter fun t => ¬ (B.relabel π).distinctRows (B.fill y t)
  have paid : (M.card:ℝ) ≤ RowSalt.fraction (Fintype.card β) r *
      (Fintype.card (W r P):ℝ)^(r*Fintype.card H*m) := by
    rw [Fintype.card_fun,h.marked_size,Nat.cast_pow] at cost
    exact cost
  obtain ⟨U,small,all,hit⟩ := lift_tagged B.splitSites M F chains cover
  refine ⟨π,U,prep,?_,all,?_⟩
  · apply le_trans (Nat.cast_le.mpr small)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg _)
  intro z bad
  apply hit
  exact mem_filter.mpr ⟨mem_univ _,fun good => bad (((B.relabel π).fill_distinct y z).mp good)⟩

#print axioms Prepared.repair
end
end Tickets.Deck.Space
