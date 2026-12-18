import Extrema

/-!
A packing on two profiles which agree off j. Every ambient chain
can contain at most one selected strict flag. The two profiles may
coincide, so this also includes the ordinary single-layer lower bound.
-/
namespace History
open FlagWords Finset
open scoped Classical
noncomputable section
variable {X : Type} [PartialOrder X] [Fintype X] {r : ℕ}

def twoWitness (rank : X → ℕ) (j : Fin r) (S : Finset (Fin r → X)) : Prop :=
  ∃ u v : Fin r → ℕ, (∀ k, k ≠ j → u k = v k) ∧ S ⊆ layer rank u ∪ layer rank v ∧
    ∀ C : Finset X, Chain C → ∀ x ∈ S, ∀ y ∈ S,
      (∀ k, x k ∈ C) → (∀ k, y k ∈ C) → x = y

def twoWidth (rank : X → ℕ) (j : Fin r) : ℕ :=
  ((univ : Finset (Fin r → X)).powerset.filter (twoWitness rank j)).sup card

theorem two_le (rank : X → ℕ) (j : Fin r) (u v : Fin r → ℕ)
    (away : ∀ k, k ≠ j → u k = v k) (S : Finset (Fin r → X))
    (sub : S ⊆ layer rank u ∪ layer rank v)
    (one : ∀ C : Finset X, Chain C → ∀ x ∈ S, ∀ y ∈ S,
      (∀ k, x k ∈ C) → (∀ k, y k ∈ C) → x = y) :
    S.card ≤ twoWidth rank j := by
  unfold twoWidth
  exact le_sup (f := card) (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),u,v,away,sub,one⟩)

theorem two_attained (rank : X → ℕ) (j : Fin r) :
    ∃ S : Finset (Fin r → X), ∃ u v : Fin r → ℕ,
      (∀ k, k ≠ j → u k = v k) ∧ S ⊆ layer rank u ∪ layer rank v ∧
      (∀ C : Finset X, Chain C → ∀ x ∈ S, ∀ y ∈ S,
        (∀ k, x k ∈ C) → (∀ k, y k ∈ C) → x = y) ∧ S.card = twoWidth rank j := by
  let T := (univ : Finset (Fin r → X)).powerset.filter (twoWitness rank j)
  have exists_empty : twoWitness rank j ∅ := by
    refine ⟨0,0,fun _ _ => rfl,empty_subset _,?_⟩
    intro C _ x hx
    exact False.elim (notMem_empty x hx)
  have ne : T.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),exists_empty⟩⟩
  obtain ⟨S,hS,eq⟩ := exists_mem_eq_sup T ne card
  obtain ⟨u,v,away,sub,one⟩ := (mem_filter.mp hS).2
  exact ⟨S,u,v,away,sub,one,eq.symm⟩

theorem two_le_relaxed (rank : X → ℕ) (j : Fin r) :
    (twoWidth rank j : ℝ) ≤ relaxed r X := by
  obtain ⟨S,u,v,_,sub,one,eq⟩ := two_attained rank j
  rw [← eq]
  apply le_csInf ⟨_,min_mem⟩
  rintro _ ⟨F,w,h,rfl⟩
  refine Fractional.packing S w h.2.1 (fun x i => ∀ k, x k ∈ i.val) ?_ ?_
  · intro x hx
    apply h.2.2 x
    rcases mem_union.mp (sub hx) with hu | hv
    · exact (mem_layer.mp hu).1
    · exact (mem_layer.mp hv).1
  · exact fun i => one i.val (h.1 i)

theorem largest_le_two {rank : X → ℕ} (hr : StrictMono rank) (j : Fin r) :
    largest r rank ≤ twoWidth rank j := by
  unfold largest
  apply Finset.sup_le
  intro z _
  let u := rank ∘ z
  apply two_le rank j u u (fun _ _ => rfl) _ subset_union_left
  intro C chain x hx y hy hxC hyC
  funext k
  exact Adaptive.chain_rank_unique hr chain (hxC k) (hyC k)
    (((mem_layer.mp hx).2 k).trans ((mem_layer.mp hy).2 k).symm)

theorem two_le_twice (rank : X → ℕ) (j : Fin r) :
    twoWidth rank j ≤ 2 * largest r rank := by
  obtain ⟨S,u,v,_,sub,_,eq⟩ := two_attained rank j
  rw [← eq,two_mul]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add (layer_le rank u) (layer_le rank v)))

#print axioms two_le
#print axioms two_attained
#print axioms two_le_relaxed
#print axioms largest_le_two
#print axioms two_le_twice
end
end History
