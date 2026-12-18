import CoverWords

/-! A cut label prevents an accidental reversal when a chain is
restricted to fewer coordinates and fixed coordinates are reinserted. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords Dasef.Joint
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K L b m w : ℕ} {A : Deck rank r}
  [Fintype X] [Fintype β] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B : Space A X β S H K} {ℓ : Fin r → ℤ} {ε e κ : ℝ}

def tagged (z : X → W r P) (j : Fin r) (x : X) := (j,(z x).val j)

def label (w : W r P) (j : Fin r) := (j,w.val j)

omit [Fintype X] [Fintype β] [Fintype S] [Fintype H] in
theorem colored (B : Space A X β S H K) : B.experiment.Coherent label := by
  have h := B.coherent
  refine ⟨fun w _ _ le => ⟨le,h.mono w le⟩,?_,?_⟩
  · intro i d t j
    have edge := h.ordinary i d t j
    exact ⟨⟨le_rfl,edge.1⟩,fun ne => Prod.ext rfl (edge.2 ne)⟩
  intro m j
  have edge := h.marker m j
  exact ⟨⟨le_rfl,edge.1⟩,fun ne => Prod.ext rfl (edge.2 ne)⟩

theorem Prepared.tagged_cover (ready : B.Prepared b m w ℓ) (rounds : Rounds ((2*K)^r) ε κ)
    (he : 0 ≤ e) (le : e ≤ 1) (hp : 0 < ε)
    (slots : r*(2*K) ≤ Fintype.card β) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (strict : StrictMono B.level) (y : X → W r P)
    (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j) :
    ∃ F : Finset (Finset (X → Fin r × P)),
      (F.card:ℝ) ≤ (1+ε)*((1+e)*History.largest r (total rank (X:=X))) ∧
      (∀ C ∈ F, Chain C) ∧
      ∀ z, B.qualifies L e z → ∃ C ∈ F, ∀ j, tagged z j ∈ C := by
  let : Nonempty (Fin A.D) := ⟨⟨0,A.pos⟩⟩
  have norm : B.experiment.Ranked B.span B.level := by
    rw [ready.width,ready.level]
    exact ready.ranked
  let V := {z : X → W r P // B.qualifies L e z}
  have valid (v : V) : ∃ u : Request X (W r P) (Fin r) β (Fin A.D) S K,
      u.target = v.val ∧ Nonempty (u.Cost B.experiment B.span B.level L (B.budget e)) := by
    obtain ⟨box,inj,⟨c⟩⟩ := v.property
    exact ⟨_,rfl,⟨c.cost norm (B.pricing v.val box inj ready.onto) he le⟩⟩
  choose u hu using valid
  obtain ⟨pos,max⟩ := B.anchor strict y word
  have amt : 0 < B.budget e := mul_pos (by linarith) (Nat.cast_pos.mpr pos)
  obtain ⟨F,bound,chains,all⟩ := physical_at rounds B.experiment label u norm
    B.colored ready.ordered ready.balanced slots pos amt hl small
    (fun v => Classical.choice (hu v).2)
  refine ⟨F,bound.trans ?_,chains,?_⟩
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr max) (by linarith)) (by linarith)
  intro z hz
  obtain ⟨C,hC,hit⟩ := all ⟨z,hz⟩
  rw [(hu ⟨z,hz⟩).1] at hit
  exact ⟨C,hC,hit⟩

#print axioms colored
#print axioms Prepared.tagged_cover
end
end Tickets.Deck.Space
