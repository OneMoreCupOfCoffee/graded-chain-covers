import PhysicalOrder
import LocalFlags

/-! A single actual chain can serve all words visible from one pair
of ordinary and marker draws. For the alphabet of weak flags the
only letter assumption needed is the existing local move condition. -/
namespace Reversal.Experiment
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H P : Type} {K r : ℕ} [PartialOrder P]

theorem Sight.common [LinearOrder J] [Fintype X] [Fintype P] [AddCommGroup H]
    {a : Experiment X W G J β D S H K} {read : W → J → P}
    (ord : a.table.Ordered) (ok : a.Coherent read)
    (z : Trial X W J β D S K) (ω : MarkerDraw (a.markers.stocks z.2.2.1)) :
    ∃ C : Finset (X → P), FlagWords.Chain C ∧
      ∀ c u, a.Sight z ω c u → ∀ j, (fun x => read (u x) j) ∈ C := by
  let C := univ.filter (fun f : X → P =>
    ∃ c u j, a.Sight z ω c u ∧ (fun x => read (u x) j) = f)
  refine ⟨C,?_,fun c u hu j =>
    mem_filter.mpr ⟨mem_univ _,c,u,j,hu,rfl⟩⟩
  intro f hf g hg
  obtain ⟨c,u,j,hu,rfl⟩ := (mem_filter.mp hf).2
  obtain ⟨d,v,k,hv,rfl⟩ := (mem_filter.mp hg).2
  rcases lt_trichotomy j k with lt|eq|gt
  · exact Or.inl (Sight.cross ord ok hu hv lt)
  · subst k
    exact Sight.nested ord ok hu hv j
  exact Or.inr (Sight.cross ord ok hv hu gt)

open LocalFlags

theorem one_cut_of_move {j : Fin r} {u v : LocalFlags.W r P}
    (m : Moves j u v) : OneCut Subtype.val j u v := by
  intro k
  by_cases h : j = k
  · subst k
    exact ⟨m.2.1.le,fun ne => (ne rfl).elim⟩
  exact ⟨(m.1 k (Ne.symm h)).le,fun _ => m.1 k (Ne.symm h)⟩

theorem coherent_moves (a : Experiment X (LocalFlags.W r P) G (Fin r) β D S H K)
    (ordinary : ∀ (i : Place (Fin r) K) b d,
      Moves i.1 (a.T i b d).lo (a.T i b d).hi)
    (marker : ∀ m : Fin r × H,
      Moves m.1 (a.markers.letter m false) (a.markers.letter m true)) :
    a.Coherent Subtype.val :=
  ⟨fun w => w.property,fun i b d => one_cut_of_move (ordinary i b d),
    fun m => one_cut_of_move (marker m)⟩

#print axioms Sight.common
#print axioms one_cut_of_move
#print axioms coherent_moves
end
end Reversal.Experiment
