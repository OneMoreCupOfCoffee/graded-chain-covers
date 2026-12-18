import RestrictBundle

/-!
Extending one tagged chain for each admissible frozen word incurs
at most the product of the two family sizes. At the final stage,
projection of the chains preserves coverage of strict flags.
-/
namespace Reversal
open Finset LocalFlags
open scoped Classical
noncomputable section
variable {X Y Z P : Type} [PartialOrder P] {r : ℕ}

theorem lift_tagged [Fintype Z] [Fintype P] (e : X ≃ Y ⊕ Z) (M : Finset (Y → W r P))
    (F : Finset (Finset (Z → Fin r × P)))
    (chains : ∀ C ∈ F, FlagWords.Chain C)
    (cover : ∀ z : Z → W r P, ∃ C ∈ F, ∀ j, (fun x => (j,(z x).val j)) ∈ C) :
    ∃ U : Finset (Finset (X → Fin r × P)),
      U.card ≤ M.card * F.card ∧ (∀ C ∈ U, FlagWords.Chain C) ∧
      ∀ y : X → W r P, (fun i => y (e.symm (.inl i))) ∈ M →
        ∃ C ∈ U, ∀ j, (fun x => (j,(y x).val j)) ∈ C := by
  let step (p : ↥M × ↥F) := extend_tagged e p.1.val _
    (bundle_of_tagged p.2.val (chains _ p.2.property))
  let build (p : ↥M × ↥F) := (step p).choose
  refine ⟨univ.image build,?_,?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
  · intro C h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact (step p).choose_spec.1
  intro y fixed
  obtain ⟨C,hC,hit⟩ := cover (fun i => y (e.symm (.inr i)))
  let p : ↥M × ↥F := (⟨_,fixed⟩,⟨C,hC⟩)
  exact ⟨build p,mem_image_of_mem build (mem_univ p),
    (step p).choose_spec.2 y (fun _ => rfl) (mem_filter.mpr ⟨mem_univ _,hit⟩)⟩

theorem forget_tagged (F : Finset (Finset (X → Fin r × P)))
    (chains : ∀ C ∈ F, FlagWords.Chain C)
    (cover : ∀ z : X → W r P, ∃ C ∈ F, ∀ j, (fun x => (j,(z x).val j)) ∈ C) :
    ∃ U : Finset (Finset (X → P)), U.card ≤ F.card ∧ FlagWords.StrictCover r U := by
  let plain := fun y : X → Fin r × P => fun x => (y x).2
  let project := fun C : Finset (X → Fin r × P) => C.image plain
  refine ⟨F.image project,card_image_le,?_,?_⟩
  · intro A hA f hf g hg
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hg
    exact (chains C hC x hx y hy).imp (fun le i => (le i).2) (fun le i => (le i).2)
  intro f
  let y : X → W r P := fun x => ⟨fun j => f.val j x,fun _ _ le => f.property.monotone le x⟩
  obtain ⟨C,hC,hit⟩ := cover y
  exact ⟨project C,mem_image_of_mem project hC,fun j => mem_image_of_mem plain (hit j)⟩

#print axioms lift_tagged
#print axioms forget_tagged
end
end Reversal
