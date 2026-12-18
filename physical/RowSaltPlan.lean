import DeckDecode
import DeckGrid

/-!
Relabel rows independently at each cut in the residue decoder.
Physical sites, letters, all scores, rank windows and the distribution
of tickets are fixed. After relabelling, decoding a fixed word selects
the permuted row and keeps the original ticket and seed.
-/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K b m w : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  (B : Space A X β S H K) (π : Fin r → Equiv.Perm β)

def relabel : Space A X β S H K :=
  { B with encode := fun j =>
      (Equiv.prodCongr (π j).symm (Equiv.refl (Fin A.D × S))).toEmbedding.trans (B.encode j) }

theorem relabel_encode (j : Fin r) (a : β) (t : Fin A.D × S) :
    (B.relabel π).encode j (π j a,t) = B.encode j (a,t) := by
  change B.encode j ((π j).symm (π j a),t) = _
  rw [Equiv.symm_apply_apply]

theorem relabel_onto (onto : ∀ j, Function.Surjective (B.encode j)) :
    ∀ j, Function.Surjective ((B.relabel π).encode j) := by
  intro j h
  obtain ⟨⟨a,t⟩,eq⟩ := onto j h
  exact ⟨(π j a,t),(B.relabel_encode π j a t).trans eq⟩

variable [Fintype X] [Nonempty β] [Nonempty S] [AddCommGroup H]

theorem relabel_score (y : X → W r P) :
    (B.relabel π).experiment.plan.scoreOf y = B.experiment.plan.scoreOf y := rfl

theorem relabel_layer : (B.relabel π).experiment.plan.layer = B.experiment.plan.layer := rfl

theorem relabel_inside (y : X → W r P) : (B.relabel π).inBox y ↔ B.inBox y := Iff.rfl

theorem relabel_decoded (onto : ∀ j, Function.Surjective (B.encode j))
    (y : X → W r P) (j : Fin r) :
    (B.relabel π).decoded y j = (π j (B.decoded y j).1,(B.decoded y j).2) := by
  apply (B.relabel π).unpack_encode
  rw [B.relabel_score π,B.relabel_encode π]
  exact B.split_hash y onto j

theorem relabel_distinct (onto : ∀ j, Function.Surjective (B.encode j))
    (y : X → W r P) :
    (B.relabel π).distinctRows y ↔ Function.Injective (fun j => π j (B.decoded y j).1) := by
  simp only [distinctRows,B.relabel_decoded π onto]

variable [Fintype S] {B}

omit [Fintype X] in
theorem Prepared.relabel (h : B.Prepared b m w ℓ) :
    (B.relabel π).Prepared b m w ℓ := by
  refine ⟨h.rows,h.marks,B.relabel_onto π h.onto,h.width,h.level,h.ordered,
    h.balanced,h.terminal,(B.relabel π).coherent,?_⟩
  refine ⟨h.ranked.width,h.ranked.ordinary,h.ranked.marker,h.ranked.level,?_⟩
  intro g j a t e
  have eq := (B.relabel π).unpack_encode j (g j).2 a t e
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

#print axioms relabel_encode
#print axioms relabel_onto
#print axioms relabel_score
#print axioms relabel_layer
#print axioms relabel_inside
#print axioms relabel_decoded
#print axioms relabel_distinct
#print axioms Prepared.relabel
end
end Tickets.Deck.Space
