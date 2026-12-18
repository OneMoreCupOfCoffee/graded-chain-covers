import FreeActive

/-! Every word belongs to a unique full-cut rectangle. A coordinate
already bearing a designated letter can switch between the two, and
an unrelated letter remains fixed. -/
namespace Tickets.Deck.Space.Free
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] [BoundedOrder P] {r : ℕ}

private theorem inside_letter (j : Fin r) (u v : W r P)
    (h : ∀ k, v.val k = (down j u).val k ∨ v.val k = (up j u).val k) :
    u = v ∨ (pair j u ∧ pair j v) := by
  by_cases mode : pair j u
  · right
    refine ⟨mode,?_⟩
    have frozen (k : Fin r) (ne : j ≠ k) : v.val k = u.val k := by
      rcases h k with a|a
      · exact a.trans (freeze ne u).1
      · exact a.trans (freeze ne u).2
    rcases h j with a|a
    · left
      apply Subtype.ext
      funext k
      by_cases eq : j = k
      · subst k
        simpa only [down,ite_eq_left mode] using a
      rw [frozen k eq,← (freeze eq u).1,down,ite_eq_left mode]
    right
    apply Subtype.ext
    funext k
    by_cases eq : j = k
    · subst k
      simpa only [up,ite_eq_left mode] using a
    rw [frozen k eq,← (freeze eq u).2,up,ite_eq_left mode]
  left
  apply Subtype.ext
  funext k
  have a := h k
  simp only [down,up,ite_eq_right mode,or_self] at a
  exact a.symm

variable [Fintype X] (g : X → Fin r)

theorem belongs (y : X → W r P) : (box g y).inside y := by
  intro j
  let a := (active g y j).filter (fun x => y x = high P j)
  have sub : a ⊆ active g y j := filter_subset _ _
  refine ⟨a,⟨sub,Nat.zero_le _,?_⟩,?_⟩
  · change a.card ≤ 0 + (active g y j).card
    rw [zero_add]
    exact card_le_card sub
  funext x
  rw [Rectangle.point]
  change (y x).val j = if x ∈ a then (up (g x) (y x)).val j else (down (g x) (y x)).val j
  by_cases mem : x ∈ a
  · obtain ⟨active',eq⟩ := mem_filter.mp mem
    obtain ⟨atx,mode⟩ := (active_iff g y j x).mp active'
    rw [ite_eq_left mem,atx,up,ite_eq_left mode,eq]
  rw [ite_eq_right mem]
  by_cases samecut : g x = j
  · rw [samecut,down]
    split
    next mode =>
      rcases mode with lowEq|hiEq
      · rw [lowEq]
      exact (mem (mem_filter.mpr ⟨(active_iff g y j x).mpr ⟨samecut,Or.inr hiEq⟩,hiEq⟩)).elim
    rfl
  exact (freeze samecut (y x)).1.symm

theorem agree {y z : X → W r P} (hz : (box g y).inside z) (x : X) :
    y x = z x ∨ (pair (g x) (y x) ∧ pair (g x) (z x)) := by
  apply inside_letter
  intro k
  obtain ⟨a,_,eq⟩ := hz k
  have c := congrFun eq x
  rw [Rectangle.point] at c
  split at c
  · exact Or.inr c
  exact Or.inl c

theorem box_eq {y z : X → W r P} (hz : (box g y).inside z) : box g y = box g z := by
  have active_eq (j : Fin r) : active g y j = active g z j := by
    ext x
    rw [active_iff,active_iff]
    by_cases e : g x = j
    · subst j
      rcases agree g hz x with eq|⟨a,b⟩
      · rw [eq]
      simp [a,b]
    simp [e]
  have d (x : X) : down (g x) (y x) = down (g x) (z x) := by
    rcases agree g hz x with eq|⟨a,b⟩
    · rw [eq]
    simp [down,a,b]
  have u (x : X) : up (g x) (y x) = up (g x) (z x) := by
    rcases agree g hz x with eq|⟨a,b⟩
    · rw [eq]
    simp [up,a,b]
  simp only [box,active_eq,d,u]

theorem inside_iff {y z : X → W r P} : (box g y).inside z ↔ box g z = box g y :=
  ⟨fun h => (box_eq g h).symm,fun eq => eq ▸ belongs g z⟩

variable [Fintype P]

def family (P : Type) [PartialOrder P] [BoundedOrder P] [Fintype P] (g : X → Fin r) :
    Finset (Rectangle X P r) := univ.image (fun y : X → W r P => box g y)

theorem partition (y : X → W r P) : ∃! R, R ∈ family P g ∧ R.inside y := by
  refine ⟨box g y,⟨mem_image_of_mem _ (mem_univ y),belongs g y⟩,?_⟩
  rintro R ⟨mem,h⟩
  obtain ⟨z,_,rfl⟩ := mem_image.mp mem
  exact box_eq g h

#print axioms belongs
#print axioms agree
#print axioms box_eq
#print axioms inside_iff
#print axioms partition

end
end Tickets.Deck.Space.Free
