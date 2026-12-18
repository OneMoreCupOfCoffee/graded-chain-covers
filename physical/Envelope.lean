import Rectangle

/-! Every exceptional class that fits a product of cut intervals
can be paid for by the product of its binomial peaks. The rectangles
need not partition the exceptional set. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] {r : ℕ}

theorem envelope {S : Type} {T : Piece.Table X S} (ord : T.Ordered) (s : S)
    (R : (X → W r P) → Prop) (boxes : Finset (Rectangle X P r))
    (h : ∀ z, R z → ∃ B ∈ boxes, B.inside z) :
    amount R ≤ ∑ B ∈ boxes, B.fee := by
  let F (B : Rectangle X P r) := univ.image (B.piece T s)
  have lib : supports R (boxes.biUnion F) := by
    constructor
    · intro C hC
      obtain ⟨B,_,inF⟩ := mem_biUnion.mp hC
      obtain ⟨c,_,rfl⟩ := mem_image.mp inF
      exact B.ordered T s ord c
    intro z hz
    obtain ⟨B,hB,inside⟩ := h z hz
    obtain ⟨c,serves⟩ := B.hit T s inside
    exact ⟨_,mem_biUnion.mpr ⟨B,hB,mem_image_of_mem (B.piece T s) (mem_univ c)⟩,serves⟩
  apply lib.bound.trans
  refine (card_biUnion_le).trans (sum_le_sum fun B _ => ?_)
  exact card_image_le.trans_eq (card_univ.trans B.number)

namespace Rectangle
variable (R : Rectangle X P r)
def strict : Prop := ∀ j, ∀ x ∈ (R.band j).sites, R.low j x < R.high j x

def corner (c : R.Index) (x : X) : W r P :=
  ⟨fun j => R.point j (c j).val x,by
    intro i j le
    rcases le.eq_or_lt with h|h
    · rw [h]
    exact R.before h _ _ x⟩

theorem corner_in (c : R.Index) : R.inside (R.corner c) := by
  intro j
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp (c j).property
  exact ⟨(c j).val,⟨sub,sz.symm ▸ mem_Icc.mp (R.band j).peak_mem⟩,rfl⟩

theorem reflects (strict : R.strict) {j : Fin r} (a b : ↥(R.band j).peaks)
    (le : R.point j a.val ≤ R.point j b.val) : a = b := by
  have incl : a.val ⊆ b.val := by
    intro x xa
    by_contra out
    have wrong := le x
    rw [point,point,ite_eq_left xa,ite_eq_right out] at wrong
    exact (strict j x ((mem_powersetCard.mp a.property).1 xa)).not_ge wrong
  exact Subtype.ext (eq_of_subset_of_card_le incl
    ((mem_powersetCard.mp b.property).2.trans (mem_powersetCard.mp a.property).2.symm).le)

theorem necessary [Fintype X] [Fintype P] (strict : R.strict) : R.fee ≤ amount R.inside := by
  obtain ⟨F,good,hF⟩ := realize R.inside
  choose C mem hit using fun c => good.2 (R.corner c) (R.corner_in c)
  let select : R.Index → ↥F := fun c => ⟨C c,mem c⟩
  have inj : Function.Injective select := by
    intro a b eq
    have same : C a = C b := congrArg Subtype.val eq
    funext j
    have hb := hit b j
    rw [← same] at hb
    rcases good.1 _ (mem a) _ (hit a j) _ hb with le|ge
    · exact R.reflects strict (a j) (b j) (fun x => (le x).2)
    exact (R.reflects strict (b j) (a j) (fun x => (ge x).2)).symm
  rw [← R.number,← hF,← Fintype.card_coe]
  exact Fintype.card_le_of_injective select inj

theorem exact_fee [Fintype X] [Fintype P] (h : R.strict) : amount R.inside = R.fee := by
  obtain ⟨T,ord,_⟩ := BandSampler.window_table Unit X
  have le := envelope ord () R.inside {R} (fun _ i => ⟨R,mem_singleton_self R,i⟩)
  rw [sum_singleton] at le
  exact le.antisymm (R.necessary h)

#print axioms corner_in
#print axioms reflects
#print axioms necessary
#print axioms exact_fee
end Rectangle
#print axioms envelope
end
end Tickets.Deck.Space
