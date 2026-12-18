import TaggedCost

/-! A bound with two explicit remainders. Repeated ordinary row
names are charged to a smaller power. Everything else excluded by
the numerical test is charged its actual tagged covering number. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords Dasef.Joint
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K L b m w : ℕ} {A : Deck rank r}
  [Fintype X] [Fintype β] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B : Space A X β S H K} {ℓ : Fin r → ℤ} {ε e κ : ℝ}

def leftover (B : Space A X β S H K) (L : ℕ) (e : ℝ) (z : X → W r P) :=
  B.distinctRows z ∧ ¬B.qualifies L e z

def surcharge (B : Space A X β S H K) (m : ℕ) : ℝ :=
  RowSalt.fraction (Fintype.card β) r * (Fintype.card (W r P):ℝ)^(r*Fintype.card H*m) *
    allCost P B.Rest r

theorem Prepared.recur (h : B.Prepared b m w ℓ) (rounds : Rounds ((2*K)^r) ε κ)
    (he : 0 ≤ e) (le : e ≤ 1) (hp : 0 < ε)
    (slots : r*(2*K) ≤ Fintype.card β) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (strict : StrictMono B.level) (y : X → W r P)
    (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j) :
    ∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (allCost P X r:ℝ) ≤ (1+ε)*((1+e)*History.largest r (total rank (X:=X))) +
        B.surcharge m + amount ((B.relabel π).leftover L e) := by
  obtain ⟨F,hf,sf⟩ := realize (fun _ : B.Rest → W r P => True)
  obtain ⟨π,U,ready,du,cu,hu⟩ := h.repair y F hf.1 (fun z => hf.2 z trivial)
  obtain ⟨T,dt,ct,ht⟩ := ready.tagged_cover rounds he le hp slots hl small strict y word
  obtain ⟨A,ha,sa⟩ := realize ((B.relabel π).leftover L e)
  have full : supports (fun _ : X → W r P => True) (T ∪ U ∪ A) := by
    constructor
    · intro C hC
      rcases mem_union.mp hC with old|third
      · exact (mem_union.mp old).elim (ct C) (cu C)
      exact ha.1 C third
    intro z _
    by_cases good : (B.relabel π).qualifies L e z
    · obtain ⟨C,mem,hit⟩ := ht z good
      exact ⟨C,mem_union_left _ (mem_union_left _ mem),hit⟩
    by_cases inj : (B.relabel π).distinctRows z
    · obtain ⟨C,mem,hit⟩ := ha.2 z ⟨inj,good⟩
      exact ⟨C,mem_union_right _ mem,hit⟩
    obtain ⟨C,mem,hit⟩ := hu z inj
    exact ⟨C,mem_union_left _ (mem_union_right _ mem),hit⟩
  have n := full.bound.trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le T U) A.card))
  rw [sf] at du
  refine ⟨π,ready,le_trans (Nat.cast_le.mpr n) ?_⟩
  rw [Nat.cast_add,Nat.cast_add,sa]
  exact add_le_add_left (add_le_add dt du) _

#print axioms Prepared.recur
end
end Tickets.Deck.Space
