import Envelope

/-! Freeze the coordinates of a specified flag word while leaving
the rectangle on the complementary coordinates unchanged. -/
namespace Tickets.Deck.Space.Rectangle
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X Y Z P : Type} [PartialOrder P] {r : ℕ}
  (R : Rectangle Z P r) (e : X ≃ Y ⊕ Z) (v : Y → W r P)

private def inZ : Z ↪ X :=
  ⟨fun i => e.symm (.inr i),fun _ _ h => Sum.inr.inj (e.symm.injective h)⟩

def extend : Rectangle X P r where
  band := fun j => ⟨(R.band j).sites.map (inZ e),(R.band j).base,(R.band j).span⟩
  valid := fun j => by
    simpa only [Piece.Window.valid,card_map] using R.valid j
  low := fun j x => Sum.elim (fun i => (v i).val j) (R.low j) (e x)
  high := fun j x => Sum.elim (fun i => (v i).val j) (R.high j) (e x)
  rise := by
    intro j x
    dsimp only
    cases e x with
    | inl i => exact le_rfl
    | inr i => exact R.rise j i
  cross := by
    intro j k lt x
    dsimp only
    cases e x with
    | inl i => exact (v i).property lt.le
    | inr i => exact R.cross j k lt i

theorem fee_extend : (R.extend e v).fee = R.fee := by
  apply prod_congr rfl
  intro j _
  let t := R.band j
  let u := (R.extend e v).band j
  have eq : u.sites.card = t.sites.card := card_map (inZ e)
  change u.sites.card.choose u.peak = t.sites.card.choose t.peak
  rw [eq]
  apply le_antisymm
  · exact t.peak_exists.choose_spec.2 u.peak u.peak_mem
  rw [← eq]
  exact u.peak_exists.choose_spec.2 t.peak t.peak_mem

theorem inside_extend {z : X → W r P}
    (eq : (fun i => z (e.symm (.inl i))) = v)
    (hz : R.inside (fun i => z (e.symm (.inr i)))) :
    (R.extend e v).inside z := by
  intro j
  obtain ⟨a,⟨sub,sz⟩,p⟩ := hz j
  refine ⟨a.map (inZ e),⟨map_subset_map.mpr sub,?_⟩,?_⟩
  · rw [card_map]
    exact sz
  funext x
  obtain ⟨i,rfl⟩ := e.symm.surjective x
  cases i with
  | inl i =>
    have h : z (e.symm (.inl i)) = v i := congrFun eq i
    simp [point,extend,transpose,h]
  | inr i =>
    have h : e.symm (.inr i) ∈ a.map (inZ e) ↔ i ∈ a := mem_map' (inZ e)
    simpa only [point,extend,transpose,h,Equiv.apply_symm_apply,Sum.elim_inr] using congrFun p i

theorem lift_family (M : Finset (Y → W r P)) (boxes : Finset (Rectangle Z P r))
    (cover : ∀ z : Z → W r P, ∃ R ∈ boxes, R.inside z) :
    ∃ D : Finset (Rectangle X P r),
      (∀ z : X → W r P, (fun i => z (e.symm (.inl i))) ∈ M → ∃ R ∈ D, R.inside z) ∧
      (∑ R ∈ D, R.fee) ≤ M.card * ∑ R ∈ boxes, R.fee := by
  let lift (p : (Y → W r P) × Rectangle Z P r) := p.2.extend e p.1
  refine ⟨(M ×ˢ boxes).image lift,?_,?_⟩
  · intro z hz
    obtain ⟨B,hB,hit⟩ := cover (fun i => z (e.symm (.inr i)))
    let p := ((fun i => z (e.symm (.inl i))),B)
    have hp : p ∈ M ×ˢ boxes := mem_product.mpr ⟨hz,hB⟩
    exact ⟨_,mem_image_of_mem lift hp,B.inside_extend e _ rfl hit⟩
  refine (sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)).trans ?_
  simp only [sum_product,lift,fee_extend,sum_const,smul_eq_mul,le_refl]

#print axioms extend
#print axioms fee_extend
#print axioms inside_extend
#print axioms lift_family
end
end Tickets.Deck.Space.Rectangle
