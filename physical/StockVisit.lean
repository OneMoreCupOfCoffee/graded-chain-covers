import StockAdvance

/-! Consecutive visits to the same row consume fresh sites from one
permutation. Negative and positive bands use opposite initial lists. -/
namespace Reversal.Stock
open Finset
open scoped Classical
noncomputable section
variable {X M W : Type} [DecidableEq X]
variable {S : Finset X} (e : Fin S.card ↪ ↥S)

theorem fresh (n : Fin S.card) : (e n).val ∈ remaining e n.val := by
  refine mem_filter.mpr ⟨(e n).property,fun j lt eq => ?_⟩
  have h := e.injective (Subtype.ext eq)
  exact (ne_of_lt lt) (congrArg Fin.val h)

theorem visit (n : Fin S.card) :
    remaining e (n.val + 1) = (remaining e n.val).erase (e n).val := by
  ext x
  simp only [remaining,mem_filter,mem_erase]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨(h n (Nat.lt_succ_self _)).symm,hx,fun j hj => h j (by omega)⟩
  rintro ⟨ne,hx,h⟩
  refine ⟨hx,fun j hj => ?_⟩
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prior|same
  · exact h j prior
  have eq : j = n := Fin.ext same
  subst j
  exact ne.symm

theorem stock_size {n : ℕ} (ok : n ≤ S.card) :
    (remaining e n).card + n = S.card := by
  induction n with
  | zero => simp [remaining_zero]
  | succ n h =>
    let i : Fin S.card := ⟨n,ok⟩
    have prev := h (by omega)
    have eq : (remaining e (n+1)).card = (remaining e n).card - 1 := by
      rw [visit e i,card_erase_of_mem (fresh e i)]
    omega

namespace Region
variable (R : Region M X W) (y : X → W) (ω : MarkerDraw (R.stocks y))

theorem next_site (m : M) (b : Bool) (n : Fin (R.stocks y (m,b)).card) :
    let x := (ω (m,b) n).val
    R.advance y ω m b n.val x = R.letter m b ∧
    R.advance y ω m b (n.val+1) x = R.letter m (!b) ∧
    ∀ z, z ≠ x → R.advance y ω m b (n.val+1) z = R.advance y ω m b n.val z := by
  have mem := (ω (m,b) n).property
  have old := ((R.stock_mem _ _ _ _).mp mem).2
  dsimp only
  constructor
  · simp [advance,fresh _ n,old]
  constructor
  · simp [advance,visit _ n,mem]
  intro z ne
  simp [advance,visit _ n,ne]

theorem high_promote (m : M) (n : ℕ) :
    R.stocks (R.advance y ω m false n) (m,true) =
    R.stocks y (m,true) ∪ (R.stocks y (m,false) \ remaining (ω (m,false)) n) :=
  R.advance_target y ω m false n

theorem high_demote (m : M) (n : ℕ) :
    R.stocks (R.advance y ω m true n) (m,true) = remaining (ω (m,true)) n :=
  R.advance_source y ω m true n

/-- The conventional sign is the source bit. true demotes below the
anchor, false promotes above it. Crossing zero needs no comparison
between lengths because each update takes place on its own list. -/
theorem high_nested (m : M) {b c : Bool} {s t : ℕ}
    (order : (b = true ∧ c = true ∧ t ≤ s) ∨ (b = true ∧ c = false) ∨
      (b = false ∧ c = false ∧ s ≤ t)) :
    R.stocks (R.advance y ω m b s) (m,true) ⊆
      R.stocks (R.advance y ω m c t) (m,true) := by
  rcases order with ⟨rfl,rfl,le⟩|⟨rfl,rfl⟩|⟨rfl,rfl,le⟩
  · rw [R.high_demote,R.high_demote]
    exact remaining_nested _ le
  · rw [R.high_demote,R.high_promote]
    exact (filter_subset _ _).trans subset_union_left
  rw [R.high_promote,R.high_promote]
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ h
  obtain ⟨low,out⟩ := mem_sdiff.mp h
  exact mem_union_right _ (mem_sdiff.mpr ⟨low,fun later => out (remaining_nested _ le later)⟩)

#print axioms Reversal.Stock.fresh
#print axioms Reversal.Stock.visit
#print axioms Reversal.Stock.stock_size
#print axioms next_site
#print axioms high_promote
#print axioms high_demote
#print axioms high_nested
end Region
end
end Reversal.Stock
