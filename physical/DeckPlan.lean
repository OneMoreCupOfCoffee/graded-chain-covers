import SignedTickets
import PhysicalChain
import AlignChange

/-!
A rank-compatible finite deck specifies every ordinary letter pair.
Ticket zero supplies one legal pair at each marker cut. Ordinary and
marker sites are disjoint. The additive score records the rank of
each cut and, on a marker, its rank times the marker name.
-/
namespace Tickets.Deck
open Finset LocalFlags Reversal Reversal.Walk
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ}

structure Space (A : Deck rank r) (X β S H : Type) (K : ℕ) where
  pos : 0 < K
  row : β → Finset X
  mark : Fin r × H → Finset X
  apart : ∀ b c, b ≠ c → Disjoint (row b) (row c)
  separate : ∀ m n, m ≠ n → Disjoint (mark m) (mark n)
  free : ∀ b m, Disjoint (row b) (mark m)
  span : ℕ
  level : Fin r → ℤ
  encode : Fin r → (β × (Fin A.D × S)) ↪ H
  table : Piece.Table X S

namespace Space
variable {A : Deck rank r} (B : Space A X β S H K)

def ticket (i : Place (Fin r) K) (b : β) (d : Fin A.D) : Piece.Ticket X (W r P) where
  row := B.row b
  lo := (A.draw i.1 d).val.1
  hi := (A.draw i.1 d).val.2
  distinct := A.endpoints i.1 true d
  span := B.span
  slot := i.2.val

def markers : Stock.Region (Fin r × H) X (W r P) where
  sites := B.mark
  letter m top := if top then (A.draw m.1 ⟨0,A.pos⟩).val.2 else (A.draw m.1 ⟨0,A.pos⟩).val.1
  apart := B.separate
  distinct := by
    intro m top
    cases top
    · exact A.endpoints m.1 true ⟨0,A.pos⟩
    exact A.endpoints m.1 false ⟨0,A.pos⟩

variable [AddCommGroup H]

def residue (x : X) : H :=
  if h : ∃ m, x ∈ B.mark m then h.choose.2 else 0

theorem ordinary_zero (b : β) {x : X} (hx : x ∈ B.row b) : B.residue x = 0 := by
  have no : ¬ ∃ m, x ∈ B.mark m := by
    rintro ⟨m,hm⟩
    exact disjoint_left.mp (B.free b m) hx hm
  rw [residue,dite_eq_right no]

theorem marker_name (m : Fin r × H) {x : X} (hx : x ∈ B.mark m) : B.residue x = m.2 := by
  have yes : ∃ n, x ∈ B.mark n := ⟨m,hx⟩
  have eq : yes.choose = m := by
    by_contra ne
    exact disjoint_left.mp (B.separate _ _ ne) yes.choose_spec hx
  rw [residue,dite_eq_left yes,eq]

def score (x : X) (w : W r P) (j : Fin r) : ℤ × H :=
  ((rank (w.val j):ℤ),rank (w.val j) • B.residue x)

theorem gain (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (x : X) (j : Fin r) (d : Fin A.D) :
    B.score x (A.draw j d).val.2 - B.score x (A.draw j d).val.1 =
      Experiment.stamp (j,B.residue x) := by
  funext i
  have h := (A.draw j d).property
  by_cases eq : j = i
  · subst i
    simp [score,Experiment.stamp,step _ _ h.2,add_smul]
  simp [score,Experiment.stamp,eq,h.1 i (Ne.symm eq)]

variable [Nonempty β] [Nonempty S]

def unpack (j : Fin r) (v : H) : β × (Fin A.D × S) :=
  if h : ∃ w, B.encode j w = v then h.choose
  else (Classical.arbitrary β,⟨0,A.pos⟩,Classical.arbitrary S)

omit [AddCommGroup H] in
theorem unpack_encode (j : Fin r) (v : H) (b : β) (t : Fin A.D × S)
    (h : v = B.encode j (b,t)) : B.unpack j v = (b,t) := by
  have yes : ∃ w, B.encode j w = v := ⟨(b,t),h.symm⟩
  rw [unpack,dite_eq_left yes]
  exact (B.encode j).injective (yes.choose_spec.trans h)

def experiment : Experiment X (W r P) (Fin r → ℤ × H) (Fin r) β (Fin A.D) S H K where
  pos := B.pos
  score := B.score
  central g := ∀ j, (g j).1 = B.level j
  row g j := (B.unpack j (g j).2).1
  tag g j := (B.unpack j (g j).2).2
  encode j b t := B.encode j (b,t)
  T := B.ticket
  track := fun _ _ _ => rfl
  table := B.table
  markers := B.markers
  blocks :=
    ⟨fun _ _ b c _ _ ne => B.apart b c ne,fun _ b _ m => B.free b m⟩

theorem coherent : B.experiment.Coherent Subtype.val :=
  Experiment.coherent_moves _ (fun i _ d => (A.draw i.1 d).property)
    (fun m => (A.draw m.1 ⟨0,A.pos⟩).property)

theorem ranked (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) :
    B.experiment.Ranked B.span B.level := by
  refine ⟨fun _ _ _ => rfl,?_,?_,fun _ h => h,?_⟩
  · intro i b d x hx
    have e := B.gain step x i.1 d
    rw [B.ordinary_zero b hx] at e
    exact e
  · intro m x hx
    have e := B.gain step x m.1 ⟨0,A.pos⟩
    rw [B.marker_name m hx] at e
    exact e
  intro g j b t h
  have e := B.unpack_encode j (g j).2 b t h
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

#print axioms ordinary_zero
#print axioms marker_name
#print axioms gain
#print axioms unpack_encode
#print axioms coherent
#print axioms ranked
end Space

theorem physical_of_tests [BoundedOrder P] [Nontrivial P] (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) (hr : 2 ≤ r)
    (pass : Tests (fun x => (rank x:ℝ)) r) :
    ∃ A : Deck rank r, ∀ (X β S H : Type) [Nonempty β] [Nonempty S] [AddCommGroup H]
      (K : ℕ) (B : Space A X β S H K),
      B.experiment.Coherent Subtype.val ∧ B.experiment.Ranked B.span B.level := by
  obtain ⟨A⟩ := (deck_iff rank step hr).mp pass
  exact ⟨A,fun _ _ _ _ _ _ _ _ B => ⟨B.coherent,B.ranked step⟩⟩

#print axioms physical_of_tests
end
end Tickets.Deck
