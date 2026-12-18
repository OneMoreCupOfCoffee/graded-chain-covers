import DeckAnchor

/-!
One family of weak flag words supports a common chain after insertion
of any fixed word on disjoint sites. The retained cut tags force the
order of distinct cuts even between two different words.
-/
namespace Reversal
open Finset LocalFlags
open scoped Classical
noncomputable section
variable {X Y Z P Q : Type} [PartialOrder P] {r : ℕ}

structure bundle (G : Finset (Z → W r P)) : Prop where
  same : ∀ y ∈ G, ∀ v ∈ G, ∀ j,
    (∀ x, (y x).val j ≤ (v x).val j) ∨ (∀ x, (v x).val j ≤ (y x).val j)
  cross : ∀ y ∈ G, ∀ v ∈ G, ∀ j k : Fin r, j < k → ∀ x, (y x).val j ≤ (v x).val k

theorem bundle_of_tagged [Fintype Z] [Fintype P] (C : Finset (Z → Fin r × P))
    (h : FlagWords.Chain C) :
    bundle (univ.filter (fun y : Z → W r P => ∀ j, (fun x => (j,(y x).val j)) ∈ C)) := by
  constructor
  · intro y hy v hv j
    rcases h _ ((mem_filter.mp hy).2 j) _ ((mem_filter.mp hv).2 j) with le|ge
    · exact Or.inl fun x => (le x).2
    exact Or.inr fun x => (ge x).2
  intro y hy v hv j k lt x
  rcases h _ ((mem_filter.mp hy).2 j) _ ((mem_filter.mp hv).2 k) with le|ge
  · exact (le x).2
  exact (lt.not_ge (ge x).1).elim

/-- The common chain may use any readout monotone in the product
order of cut labels and values. Neither the inserted sites nor their
alphabet have to be finite. -/
theorem extend_read [PartialOrder Q] (e : X ≃ Y ⊕ Z) (m : Y → W r P)
    (G : Finset (Z → W r P)) (h : bundle G)
    (read : Fin r → P → Q) (mono : ∀ j k p q, j ≤ k → p ≤ q → read j p ≤ read k q) :
    ∃ C : Finset (X → Q), FlagWords.Chain C ∧
      ∀ y : X → W r P, (∀ i, y (e.symm (.inl i)) = m i) →
        (fun i => y (e.symm (.inr i))) ∈ G →
        ∀ j, (fun x => read j ((y x).val j)) ∈ C := by
  let full := fun (v : Z → W r P) (x : X) => Sum.elim m v (e x)
  let showAt := fun p : (Z → W r P) × Fin r =>
    fun x => read p.2 ((full p.1 x).val p.2)
  have lift (y v : Z → W r P) (j k : Fin r) (jk : j ≤ k)
      (le : ∀ i, (y i).val j ≤ (v i).val k) : showAt (y,j) ≤ showAt (v,k) := by
    intro x
    apply mono j k _ _ jk
    unfold full
    cases e x with
    | inl i => exact (m i).property jk
    | inr i => exact le i
  refine ⟨(G ×ˢ univ).image showAt,?_,?_⟩
  · intro a ha b hb
    obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨⟨v,k⟩,hv,rfl⟩ := mem_image.mp hb
    have ys : y ∈ G := (mem_product.mp hy).1
    have vs : v ∈ G := (mem_product.mp hv).1
    rcases lt_trichotomy j k with lt|eq|gt
    · exact Or.inl (lift y v j k lt.le (h.cross y ys v vs j k lt))
    · subst k
      exact (h.same y ys v vs j).imp (lift y v j j le_rfl) (lift v y j j le_rfl)
    exact Or.inr (lift v y k j gt.le (h.cross v vs y ys k j gt))
  intro y fixed outer j
  let z := fun i => y (e.symm (.inr i))
  refine mem_image.mpr ⟨(z,j),mem_product.mpr ⟨outer,mem_univ _⟩,?_⟩
  have eq : full z = y := by
    funext x
    obtain ⟨i,rfl⟩ := e.symm.surjective x
    rw [show full z (e.symm i) = Sum.elim m z (e (e.symm i)) from rfl,
      Equiv.apply_symm_apply]
    cases i with
    | inl i => exact (fixed i).symm
    | inr i => rfl
  change (fun x => read j ((full z x).val j)) = _
  rw [eq]

variable (e : X ≃ Y ⊕ Z) (m : Y → W r P) (G : Finset (Z → W r P)) (h : bundle G)
include h

theorem extend_bundle :
    ∃ C : Finset (X → P), FlagWords.Chain C ∧
      ∀ y : X → W r P, (∀ i, y (e.symm (.inl i)) = m i) →
        (fun i => y (e.symm (.inr i))) ∈ G →
        ∀ j, (fun x => (y x).val j) ∈ C :=
  extend_read e m G h (fun _ p => p) (fun _ _ _ _ _ le => le)

theorem extend_tagged :
    ∃ C : Finset (X → Fin r × P), FlagWords.Chain C ∧
      ∀ y : X → W r P, (∀ i, y (e.symm (.inl i)) = m i) →
        (fun i => y (e.symm (.inr i))) ∈ G →
        ∀ j, (fun x => (j,(y x).val j)) ∈ C :=
  extend_read e m G h Prod.mk (fun _ _ _ _ jk le => ⟨jk,le⟩)

#print axioms bundle_of_tagged
#print axioms extend_read
#print axioms extend_bundle
#print axioms extend_tagged
end
end Reversal
