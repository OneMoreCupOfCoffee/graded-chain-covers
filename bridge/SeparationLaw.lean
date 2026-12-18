import Criterion
import TwoLayerGap
import Mathlib.Order.Interval.Finset.Basic

/-!
The separating score on weak flags extends to all tuples. This gives
the same domain as the two-layer packing argument, including tuples
which could never themselves occur as a flag.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [BoundedOrder P] [Fintype P] {r : ℕ}

theorem compare (j : Fin r) (h : W r P → ℝ)
    (inc : ∀ x y, Moves j x y → h x < h y)
    (x y : W r P) (same : Same j x y) (le : x.val j ≤ y.val j) : h x ≤ h y := by
  let V := Set.Icc (left j x) (right j x)
  let : LocallyFiniteOrder V := Fintype.toLocallyFiniteOrder
  have mon : Monotone (fun t : V => h (place j x t)) := by
    apply (monotone_iff_forall_covBy _).mpr
    intro a b ab
    apply le_of_lt
    apply inc
    constructor
    · intro i hi
      exact (place_same j x a i hi).symm.trans (place_same j x b i hi)
    · rw [place_at, place_at]
      refine ⟨ab.1,?_⟩
      intro c ac cb
      let t : V := ⟨c,a.property.1.trans ac.le,cb.le.trans b.property.2⟩
      exact ab.2 (show a < t from ac) (show t < b from cb)
  have self : Same j x x := fun _ _ => rfl
  have q := mon (show pick j x x self ≤ pick j x y same from le)
  simpa only [place_pick] using q

theorem extend (j : Fin r) (h : W r P → ℝ)
    (inc : ∀ x y, Moves j x y → h x < h y) :
    ∃ H : (Fin r → P) → ℝ, Bins.MonoAt j H ∧ ∀ x : W r P, H x.val = h x := by
  obtain ⟨m,_,least⟩ := exists_min_image (univ : Finset (W r P)) h
    ⟨⟨fun _ => ⊥,monotone_const⟩,mem_univ _⟩
  let S (a : Fin r → P) := insert m (univ.filter (fun x : W r P =>
    (∀ k, k ≠ j → x.val k = a k) ∧ x.val j ≤ a j))
  have ne (a : Fin r → P) : (S a).Nonempty := ⟨m,mem_insert_self _ _⟩
  refine ⟨fun a => (S a).sup' (ne a) h,?_,?_⟩
  · intro a b same le
    apply Finset.sup'_le
    intro x hx
    apply Finset.le_sup'
    rcases mem_insert.mp hx with e | e
    · exact mem_insert.mpr (Or.inl e)
    obtain ⟨_,f,g⟩ := mem_filter.mp e
    exact mem_insert_of_mem (mem_filter.mpr
      ⟨mem_univ _,fun k hk => (f k hk).trans (same k hk),g.trans le⟩)
  · intro x
    refine le_antisymm (Finset.sup'_le _ _ ?_) ?_
    · intro y hy
      rcases mem_insert.mp hy with e | e
      · rw [e]; exact least x (mem_univ _)
      obtain ⟨_,s,l⟩ := mem_filter.mp e
      exact compare j h inc y x s l
    · exact Finset.le_sup' h (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_univ x,fun _ _ => rfl,le_rfl⟩))

variable [Nontrivial P]

theorem separator (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) (fail : ¬ Tests ρ r) :
    ∃ (j : Fin r) (d : W r P → ℝ) (h : (Fin r → P) → ℝ),
      Dual ρ j d ∧ Bins.MonoAt j h ∧ 0 < ∑ x, h x.val * d x := by
  obtain ⟨j,d,h,hd,mono,pos⟩ := obstruction ρ step hr fail
  obtain ⟨H,hm,he⟩ := extend j h mono
  exact ⟨j,d,H,hd,hm,by simpa only [he] using pos⟩

#print axioms compare
#print axioms extend
#print axioms separator
end LocalFlags
