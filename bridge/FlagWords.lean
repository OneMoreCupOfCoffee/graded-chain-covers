import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
The reduction is for each fixed family, before taking minima. The
extension hypothesis says that every chain with at most r distinct
points lies in some chain with at least r points in the ambient poset.
That larger chain need not itself belong to the proposed cover.

Coordinates in a product have the pointwise order. Transposing a weak
flag needs no extension hypothesis. We do not assume that a strict flag
is strictly increasing in each coordinate.
-/
namespace FlagWords
universe u
variable {X P : Type u} {r n : ℕ}

def Chain [PartialOrder X] (C : Finset X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

def Extends (r : ℕ) (X : Type u) [PartialOrder X] : Prop :=
  ∀ S : Finset X, Chain S → S.card ≤ r →
    ∃ C : Finset X, Chain C ∧ S ⊆ C ∧ r ≤ C.card

abbrev StrictFlag (r : ℕ) (X : Type u) [PartialOrder X] :=
  {x : Fin r → X // StrictMono x}

abbrev WeakFlag (r : ℕ) (X : Type u) [PartialOrder X] :=
  {x : Fin r → X // Monotone x}

def StrictCover [PartialOrder X] (r : ℕ) (F : Finset (Finset X)) : Prop :=
  (∀ C ∈ F, Chain C) ∧ ∀ x : StrictFlag r X, ∃ C ∈ F, ∀ j, x.val j ∈ C

def WeakCover [PartialOrder X] (r : ℕ) (F : Finset (Finset X)) : Prop :=
  (∀ C ∈ F, Chain C) ∧ ∀ x : WeakFlag r X, ∃ C ∈ F, ∀ j, x.val j ∈ C

section Extension
variable [PartialOrder X]

/-- Sorting uses only the order induced on the chosen finite chain. -/
theorem enumerate {C : Finset X} (hc : Chain C) (hr : C.card = r) :
    ∃ x : StrictFlag r X, ∀ a ∈ C, ∃ j, x.val j = a := by
  classical
  let order : LinearOrder ↥C :=
    { (inferInstance : PartialOrder ↥C) with
      le_total := fun a b => hc a.val a.property b.val b.property
      toDecidableLE := fun _ _ => Classical.propDecidable _ }
  have count : (Finset.univ : Finset ↥C).card = r := by
    rw [Finset.card_univ, Fintype.card_coe, hr]
  let e := (Finset.univ : Finset ↥C).orderIsoOfFin count
  refine ⟨⟨fun j => (e j).val.val, fun _ _ h => e.strictMono h⟩, ?_⟩
  intro a ha
  obtain ⟨j, hj⟩ := e.surjective ⟨⟨a, ha⟩, Finset.mem_univ _⟩
  exact ⟨j, congrArg (fun t => t.val.val) hj⟩

/-- Discard repetitions, extend, then retain exactly r elements including
all those of the original flag. -/
theorem extend_flag (he : Extends r X) (x : WeakFlag r X) :
    ∃ y : StrictFlag r X, ∀ i, ∃ j, y.val j = x.val i := by
  classical
  let S := Finset.univ.image x.val
  have hs : Chain S := by
    intro a ha b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    exact (le_total i j).imp (fun h => x.property h) (fun h => x.property h)
  have hcard : S.card ≤ r := by
    refine Finset.card_image_le.trans ?_
    simp
  obtain ⟨C, hc, sub, big⟩ := he S hs hcard
  obtain ⟨D, sd, dc, hd⟩ := Finset.exists_subsuperset_card_eq sub hcard big
  have chain : Chain D := fun a ha b hb => hc a (dc ha) b (dc hb)
  obtain ⟨y, hy⟩ := enumerate chain hd
  exact ⟨y, fun i => hy _ (sd (Finset.mem_image_of_mem x.val (Finset.mem_univ i)))⟩

theorem strict_iff_weak (he : Extends r X) (F : Finset (Finset X)) :
    StrictCover r F ↔ WeakCover r F := by
  constructor
  · rintro ⟨chain, cover⟩
    refine ⟨chain, ?_⟩
    intro x
    obtain ⟨y, hy⟩ := extend_flag he x
    obtain ⟨C, hC, hit⟩ := cover y
    refine ⟨C, hC, ?_⟩
    intro i
    obtain ⟨j, hj⟩ := hy i
    rw [← hj]
    exact hit j
  · rintro ⟨chain, cover⟩
    exact ⟨chain, fun x => cover ⟨x.val, x.property.monotone⟩⟩
end Extension

section Products
variable [PartialOrder P]

theorem weak_iff_columns (x : Fin r → Fin n → P) :
    Monotone x ↔ ∀ i, Monotone (fun j => x j i) :=
  ⟨fun h i _ _ le => h le i, fun h _ _ le i => h i le⟩

/-- The alphabet consists of weak r-flags in P, one per coordinate. -/
def wordEquiv (r n : ℕ) (P : Type u) [PartialOrder P] :
    WeakFlag r (Fin n → P) ≃ (Fin n → WeakFlag r P) where
  toFun x i := ⟨fun j => x.val j i, (weak_iff_columns x.val).mp x.property i⟩
  invFun w := ⟨fun j i => (w i).val j, fun _ _ h i => (w i).property h⟩
  left_inv _ := rfl
  right_inv _ := rfl

def WordCover (r : ℕ) (F : Finset (Finset (Fin n → P))) : Prop :=
  (∀ C ∈ F, Chain C) ∧
    ∀ w : Fin n → WeakFlag r P, ∃ C ∈ F, ∀ j, (fun i => (w i).val j) ∈ C

theorem weak_iff_words (F : Finset (Finset (Fin n → P))) :
    WeakCover r F ↔ WordCover r F := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun w => h ((wordEquiv r n P).symm w)⟩
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun x => h (wordEquiv r n P x)⟩

theorem strict_iff_words (he : Extends r (Fin n → P)) (F : Finset (Finset (Fin n → P))) :
    StrictCover r F ↔ WordCover r F :=
  (strict_iff_weak he F).trans (weak_iff_words F)
end Products

#print axioms enumerate
#print axioms extend_flag
#print axioms strict_iff_weak
#print axioms weak_iff_columns
#print axioms wordEquiv
#print axioms weak_iff_words
#print axioms strict_iff_words
end FlagWords
