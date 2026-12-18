import SharedLaw

/-!
All actual draws have the same physical slot set I. A change of cell
changes only the presentation of I as current, moved and kept slots.
The launch layer, the zero test and the denominator transport together.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

abbrev Sample (I β A X W O : Type) :=
  (I ↪ β) × ((I → A) × ((X → W) × (I → O)))

structure Plan (I X W G J β A O : Type) where
  zero : J ↪ I
  score : X → W → G
  central : G → Prop
  row : G → J → β
  tag : G → J → A
  peaks : (I ↪ β) → (I → A) → (X → W) → I → Finset O

namespace Plan
variable {I X W G J β A O D S : Type} {p q : ℕ}

def rename (e : Slot J p q ≃ I) :
    Label X W J β A O p q ≃ Sample I β A X W O :=
  Equiv.prodCongr (Equiv.embeddingCongr e (Equiv.refl β))
    (Equiv.prodCongr (Equiv.arrowCongr e (Equiv.refl A))
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl O))))

def launch (a : Plan I X W G J β A O) (e : Slot J p q ≃ I) : Launch X W G J β A p q :=
  ⟨a.zero.trans e.symm.toEmbedding,a.score,a.central,a.row,a.tag⟩

variable (a : Plan I X W G J β (D × S) O)

def rack (e : Slot J p q ≃ I) (σ : RowMap J β p q) (w : Slot J p q → D × S)
    (y : X → W) (i : Slot J p q) : Finset O :=
  a.peaks (Equiv.embeddingCongr e (Equiv.refl β) σ) (w ∘ e.symm) y (e i)

variable [Fintype X] [AddCommGroup G]

def scoreOf (y : X → W) := ∑ x, a.score x (y x)

def admits (σ : I ↪ β) (w : I → D × S) (y : X → W) : Prop :=
  (∀ j, σ (a.zero j) = a.row (a.scoreOf y) j) ∧
    (∀ j, w (a.zero j) = a.tag (a.scoreOf y) j)

theorem transport (e : Slot J p q ≃ I) (σ : RowMap J β p q)
    (w : Slot J p q → D × S) (y : X → W) :
    a.admits (Equiv.embeddingCongr e (Equiv.refl β) σ) (w ∘ e.symm) y ↔
      (a.launch e).passes σ w y := Iff.rfl

variable [Fintype W]
def layer := univ.filter (fun y => a.central (a.scoreOf y))

theorem same_layer (e : Slot J p q ≃ I) : (a.launch e).layer = a.layer := rfl

variable [Fintype I] [Fintype β] [Fintype J] [Fintype D] [Fintype S]

def denom : ℝ :=
  (Fintype.card (I → D × S) : ℝ) * Fintype.card (I ↪ β) *
    (norm J β (D × S) * a.layer.card)

theorem same_scale (e : Slot J p q ≃ I) : (a.launch e).scale = a.denom := by
  unfold Launch.scale denom
  rw [Fintype.card_congr (Equiv.arrowCongr e (Equiv.refl (D × S))),
    Fintype.card_congr (Equiv.embeddingCongr e (Equiv.refl β)),a.same_layer]

theorem count (e : Slot J p q ≃ I) :
    Fintype.card J + p + q = Fintype.card I := by
  rw [← Fintype.card_congr e,add_assoc]
  simp only [Slot,Fintype.card_sum,Fintype.card_fin]

#print axioms transport
#print axioms same_layer
#print axioms same_scale
#print axioms count
end Plan
end
end Reversal
