import CellLibrary

/-! Keep a maximal collection of requests which do not collide.
Every other request can be assigned to a representative it collides
with. The collision relation need not be transitive. -/
namespace Reversal
open Finset Dasef.Joint
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V]

theorem representatives (B : V → V → Prop) (symm : ∀ u v, B u v → B v u) :
    ∃ R : Finset V, (∀ u ∈ R, ∀ v ∈ R, B u v → u = v) ∧
      ∀ v, ∃ u ∈ R, u = v ∨ B u v := by
  let good (R : Finset V) := ∀ u ∈ R, ∀ v ∈ R, B u v → u = v
  let pool := univ.filter good
  have ne : pool.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  obtain ⟨R,hR,top⟩ := exists_max_image pool card ne
  have ok := (mem_filter.mp hR).2
  refine ⟨R,ok,?_⟩
  intro v
  by_contra no
  push Not at no
  have out : v ∉ R := fun h => (no v h).1 rfl
  have larger : good (insert v R) := by
    intro i hi j hj h
    rcases mem_insert.mp hi with eq|hi'
    · subst i
      rcases mem_insert.mp hj with eq|hj'
      · exact eq.symm
      exact ((no j hj').2 (symm _ _ h)).elim
    rcases mem_insert.mp hj with eq|hj'
    · subst j
      exact ((no i hi').2 h).elim
    exact ok i hi' j hj' h
  have le := top (insert v R) (mem_filter.mpr ⟨mem_univ _,larger⟩)
  rw [card_insert_of_notMem out] at le
  omega

variable {Z X I Y C J : Type} [DecidableEq X] [Fintype Z] [Fintype I] [DecidableEq I]
  [Fintype C] [PartialOrder Y] {s K L r : ℕ} {ε κ D : ℝ}

/-- If sharing a draw at one cell transfers visibility on every draw,
one chain library suffices for all requests, duplicates included. -/
theorem merged_library (rounds : Rounds s ε κ)
    (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (f : V → Fin r → Y)
    (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1) (hd : 0 < D)
    (marginal : ∀ v, 1/D ≤ markerMass P S (fun z ω => (A v z).hit ω))
    (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (label : V → C) (code : C → J → ℕ) (group : Z → J → Finset I)
    (few : Fintype.card C ≤ s) (inj : Function.Injective code) (limit : ∀ c j, code c j ≤ K)
    (profile : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∑ i ∈ group z j, (A v z).time i = code (label v) j)
    (stock : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∀ i ∈ group z j, K + L ≤ (S z i).card)
    (see : ∀ z, MarkerDraw (S z) → C → V → Prop)
    (observed : ∀ z ω u, (A u z).hit ω → see z ω (label u) u)
    (transfer : ∀ z (ω : MarkerDraw (S z)) u v, (A u z).hit ω → (A v z).hit ω → label u = label v →
      ∀ z' ω', (A u z').hit ω' → see z' ω' (label u) v)
    (nested : ∀ z ω c d u v, see z ω c u → see z ω d v →
      ∀ j, f u j ≤ f v j ∨ f v j ≤ f u j)
    (ordered : ∀ z ω c d u v, see z ω c u → see z ω d v →
      ∀ j k, j < k → f u j ≤ f v k) :
    ∃ F : Finset (Finset Y), (F.card : ℝ) ≤ (1+ε)*D ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, ∀ j, f v j ∈ C := by
  let B (u v : V) := label u = label v ∧
    ∃ z, ∃ ω : MarkerDraw (S z), (A u z).hit ω ∧ (A v z).hit ω
  have symm : ∀ u v, B u v → B v u := by
    rintro u v ⟨eq,z,ω,h,g⟩
    exact ⟨eq.symm,z,ω,g,h⟩
  obtain ⟨R,indep,all⟩ := representatives B symm
  let tile (u : ↥R) := (univ.filter (fun v => u.val = v ∨ B u.val v)).image f
  have lift (z) (ω : MarkerDraw (S z)) (u : ↥R) (hu : (A u.val z).hit ω)
      (g) (hg : g ∈ tile u) : ∃ v, f v = g ∧ see z ω (label u.val) v := by
    obtain ⟨v,inV,rfl⟩ := mem_image.mp hg
    refine ⟨v,rfl,?_⟩
    rcases (mem_filter.mp inV).2 with rfl|⟨eq,w,θ,h,k⟩
    · exact observed z ω _ hu
    exact transfer w θ _ _ h k eq z ω hu
  have lib := cell_library rounds P S (fun u : ↥R => A u.val) tile nn tot hd
    (fun u => marginal u.val) hl small (fun u => label u.val) code group few inj limit
    (fun z ω u v h k e => Subtype.ext
      (indep _ u.property _ v.property ⟨e,z,ω,h,k⟩))
    (fun z ω u h => profile z ω u.val h) (fun z ω u h => stock z ω u.val h)
    (by
      intro z ω u v h k a ha b hb j
      obtain ⟨i,rfl,si⟩ := lift z ω u h a ha
      obtain ⟨l,rfl,sl⟩ := lift z ω v k b hb
      exact nested z ω _ _ _ _ si sl j)
    (by
      intro z ω u v h k a ha b hb j p lt
      obtain ⟨i,rfl,si⟩ := lift z ω u h a ha
      obtain ⟨l,rfl,sl⟩ := lift z ω v k b hb
      exact ordered z ω _ _ _ _ si sl j p lt)
  obtain ⟨F,bound,chains,cover⟩ := lib
  refine ⟨F,bound,chains,?_⟩
  intro v
  obtain ⟨u,hu,b⟩ := all v
  obtain ⟨C,hC,serv⟩ := cover ⟨u,hu⟩
  exact ⟨C,hC,serv (f v) (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩)⟩

#print axioms representatives
#print axioms merged_library
end
end Reversal
