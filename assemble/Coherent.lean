import Library

/-!
Keep the cut labels until both kinds of comparisons are established.
At equal cuts the varying sets must be nested. Across distinct cuts
one can instead use the legal states on the two sides at each site.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {Y V : Type} [PartialOrder Y] [Fintype V] {r : ℕ}

theorem coherent (tile : V → Finset (Fin r → Y)) (hit : V → Prop)
    (nested : ∀ u v, hit u → hit v → ∀ f ∈ tile u, ∀ g ∈ tile v,
      ∀ j, f j ≤ g j ∨ g j ≤ f j)
    (ordered : ∀ u v, hit u → hit v → ∀ f ∈ tile u, ∀ g ∈ tile v,
      ∀ j k, j < k → f j ≤ g k) :
    ∃ C, whole C ∧ ∀ v, hit v → serves C (tile v) := by
  let B := (univ.filter hit).biUnion tile
  let C := B.biUnion (fun f => univ.image f)
  refine ⟨C,?_,?_⟩
  · intro x hx y hy
    obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
    obtain ⟨g,hg,hy⟩ := mem_biUnion.mp hy
    obtain ⟨u,hu,sf⟩ := mem_biUnion.mp hf
    obtain ⟨v,hv,sg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    have a := (mem_filter.mp hu).2
    have b := (mem_filter.mp hv).2
    rcases lt_trichotomy j k with lt|eq|lt
    · exact Or.inl (ordered u v a b _ sf _ sg j k lt)
    · subst k
      exact nested u v a b _ sf _ sg j
    exact Or.inr (ordered v u b a _ sg _ sf k j lt)
  intro v hv f hf j
  exact mem_biUnion.mpr ⟨f,mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hf⟩,
    mem_image_of_mem f (mem_univ j)⟩

/-- At one site, two different cuts cannot both change. A site may be
fixed at every cut. There is no bound on the number of states available
at its one varying cut. -/
theorem coherent_product {D P : Type} [PartialOrder P]
    (tile : V → Finset (Fin r → D → P)) (hit : V → Prop)
    (legal : ∀ v, hit v → ∀ f ∈ tile v, Monotone f)
    (nested : ∀ u v, hit u → hit v → ∀ f ∈ tile u, ∀ g ∈ tile v,
      ∀ j, (∀ x, f j x ≤ g j x) ∨ (∀ x, g j x ≤ f j x))
    (one : ∀ u v, hit u → hit v → ∀ f ∈ tile u, ∀ g ∈ tile v,
      ∀ x j k, j ≠ k → f j x = g j x ∨ f k x = g k x) :
    ∃ C, whole C ∧ ∀ v, hit v → serves C (tile v) := by
  refine coherent tile hit nested ?_
  intro u v hu hv f hf g hg j k lt x
  rcases one u v hu hv f hf g hg x j k lt.ne with same|same
  · rw [same]
    exact legal v hv g hg lt.le x
  rw [← same]
  exact legal u hu f hf lt.le x

/-- Binary letters with known low and high states and at most one
varying cut per site. At a fixed cut only the high-site sets on its
active coordinates need to be nested. -/
theorem coherent_binary {D P : Type} [PartialOrder P]
    (tile : V → Finset (Fin r → D → P)) (hit : V → Prop)
    (active : D → Option (Fin r)) (base : Fin r → D → P)
    (lo hi : D → P) (high : (Fin r → D → P) → Set D)
    (step : ∀ x, lo x ≤ hi x)
    (legal : ∀ v, hit v → ∀ f ∈ tile v, Monotone f)
    (write : ∀ v, hit v → ∀ f ∈ tile v, ∀ j x, f j x =
      if active x = some j then (if x ∈ high f then hi x else lo x) else base j x)
    (nested : ∀ u v, hit u → hit v → ∀ f ∈ tile u, ∀ g ∈ tile v, ∀ j,
      (∀ x, active x = some j → x ∈ high f → x ∈ high g) ∨
      (∀ x, active x = some j → x ∈ high g → x ∈ high f)) :
    ∃ C, whole C ∧ ∀ v, hit v → serves C (tile v) := by
  have le (u v : V) (hu : hit u) (hv : hit v) (f) (hf : f ∈ tile u) (g) (hg : g ∈ tile v)
      (j) (sub : ∀ x, active x = some j → x ∈ high f → x ∈ high g) (x : D) :
      f j x ≤ g j x := by
    rw [write u hu f hf,write v hv g hg]
    by_cases a : active x = some j
    · by_cases b : x ∈ high f
      · simp [a,b,sub x a b]
      by_cases c : x ∈ high g
      · simpa [a,b,c] using step x
      simp [a,b,c]
    simp [a]
  apply coherent_product tile hit legal
  · intro u v hu hv f hf g hg j
    exact (nested u v hu hv f hf g hg j).imp
      (le u v hu hv f hf g hg j) (le v u hv hu g hg f hf j)
  intro u v hu hv f hf g hg x j k ne
  by_cases a : active x = some j
  · right
    have b : active x ≠ some k := fun e => ne (Option.some.inj (a.symm.trans e))
    rw [write u hu f hf,write v hv g hg,ite_eq_right b,ite_eq_right b]
  left
  rw [write u hu f hf,write v hv g hg,ite_eq_right a,ite_eq_right a]

#print axioms coherent
#print axioms coherent_product
#print axioms coherent_binary
end
end Reversal
