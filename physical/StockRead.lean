import JointRows

/-! Both ordered lists come from the same physical anchor word.
The row merely specifies which of its two lists to consume. -/
namespace Reversal.Stock
open Finset
open scoped Classical
noncomputable section
variable {M X W J D S β : Type} {p q : ℕ}

/-- Letter false is the lower endpoint, letter true is the upper endpoint.
Sites in these physical regions may also carry unrelated frozen letters. -/
structure Region (M X W : Type) where
  sites : M → Finset X
  letter : M → Bool → W
  apart : ∀ m n, m ≠ n → Disjoint (sites m) (sites n)
  distinct : ∀ m b, letter m b ≠ letter m (!b)

namespace Region
variable (R : Region M X W)

def stocks (y : X → W) (k : M × Bool) : Finset X :=
  (R.sites k.1).filter (fun x => y x = R.letter k.1 k.2)

theorem stock_mem (y : X → W) (m : M) (b : Bool) (x : X) :
    x ∈ R.stocks y (m,b) ↔ x ∈ R.sites m ∧ y x = R.letter m b := mem_filter

theorem disjoint (y : X → W) (m : M) (b : Bool) :
    Disjoint (R.stocks y (m,b)) (R.stocks y (m,!b)) := by
  rw [disjoint_left]
  intro x h1 h2
  exact R.distinct m b (((R.stock_mem _ _ _ _).mp h1).2.symm.trans
    ((R.stock_mem _ _ _ _).mp h2).2)

/-- The event reads just the source list at the scheduled time.
The opposite list is required to retain its entire initial stock. -/
def event (target y : X → W) (source : M → Bool) (steps : M → ℕ)
    (gate : Prop) : MarkerEvent (M × Bool) X where
  gate := gate
  time := fun k => if k.2 = source k.1 then steps k.1 else 0
  rest := fun k => if k.2 = source k.1 then R.stocks target k else R.stocks y k

variable [DecidableEq X]

/-- The frame reverses each used marker. Its selectable positions are
the destination sites in the observation, and its high letter along
the *inverse* selection is the source letter of that move. -/
structure Fits (r : Frame M J X W p q) (target : X → W) (source : M → Bool) : Prop where
  base : ∀ m, ∀ x ∈ R.sites m, r.base x = target x
  sites : ∀ m, r.sites (.inl m) = R.stocks target (m,!(source m))
  other : ∀ m, r.other m = R.stocks target (m,source m)
  lo : ∀ m, r.lo (.inl m) = R.letter m (!(source m))
  hi : ∀ m, r.hi (.inl m) = R.letter m (source m)
  free : ∀ m i, Disjoint (R.sites m) (r.sites (.inr i))

variable {R} {r : Frame M J X W p q} {target y : X → W} {source : M → Bool}

/-- All sites outside the selectable destination retain their observed
letter, including those in other parts of their physical row. -/
theorem Fits.keep (ok : R.Fits r target source) (hy : r.word (r.read y) = y)
    (m : M) {x : X} (whereX : x ∈ R.sites m)
    (out : x ∉ r.sites (.inl m)) : y x = target x := by
  have free : ¬ ∃ i, x ∈ r.sites i := by
    rintro ⟨n|i,h⟩
    · by_cases eq : m = n
      · subst n
        exact out h
      rw [ok.sites] at h
      exact disjoint_left.mp (R.apart m n eq) whereX (mem_filter.mp h).1
    exact disjoint_left.mp (ok.free m i) whereX h
  have eq := congrFun hy x
  rw [Frame.word,put_out _ _ _ _ _ free] at eq
  exact eq.symm.trans (ok.base m x whereX)

theorem Fits.source_stock (ok : R.Fits r target source) (hy : r.word (r.read y) = y)
    (m : M) :
    R.stocks y (m,source m) = r.read y (.inl m) ∪ r.other m := by
  ext x
  rw [R.stock_mem,mem_union,Frame.read,mem_filter,ok.other,R.stock_mem,ok.hi]
  by_cases selected : x ∈ r.sites (.inl m)
  · have a := selected
    rw [ok.sites,R.stock_mem] at a
    have ne : target x ≠ R.letter m (source m) := fun h =>
      R.distinct m (source m) (h.symm.trans a.2)
    simp [selected,a.1,ne]
  by_cases inside : x ∈ R.sites m
  · simp [inside,selected,ok.keep hy m inside selected]
  simp [inside,selected]

theorem Fits.opposite_stock (ok : R.Fits r target source) (hy : r.word (r.read y) = y)
    (m : M) :
    R.stocks y (m,!(source m)) = r.sites (.inl m) \ r.read y (.inl m) := by
  ext x
  rw [R.stock_mem,mem_sdiff]
  by_cases selected : x ∈ r.sites (.inl m)
  · have a := selected
    rw [ok.sites,R.stock_mem] at a
    have eq := congrFun hy x
    rw [Frame.word,put_mem _ _ _ _ r.dis _ selected,ok.hi,ok.lo] at eq
    by_cases read : x ∈ r.read y (.inl m)
    · rw [ite_eq_left read] at eq
      simp [read,← eq,R.distinct m (source m)]
    rw [ite_eq_right read] at eq
    simp [selected,a.1,read,eq]
  by_cases inside : x ∈ R.sites m
  · have ne : target x ≠ R.letter m (!(source m)) := fun e =>
      selected (by rw [ok.sites,R.stock_mem]; exact ⟨inside,e⟩)
    simp [selected,ok.keep hy m inside selected,ne]
  simp [selected,inside]

theorem observed_of_allowed (ok : R.Fits r target source)
    {e : Ends p q β D S} {σ : RowMap J β p q} {w : Slot J p q → D × S}
    (hy : r.allowed e σ w y) {gate : Prop} (hg : gate) :
    observed r y (R.stocks y) (R.event target y source r.steps gate) := by
  refine ⟨hg,fun m => ⟨source m,ok.source_stock hy.1 m,?_⟩⟩
  have ne : (!(source m)) ≠ source m := by cases source m <;> decide
  simp [event,ok.other,ne]

/-- A fixed observation keeps each letter or changes it along the
selected edge. This predicate does not mention a sampled ordering. -/
def Compatible (R : Region M X W) (target y : X → W) (source : M → Bool) : Prop :=
  ∀ m, ∀ x ∈ R.sites m, y x = target x ∨
    y x = R.letter m (source m) ∧ target x = R.letter m (!(source m))

def Enough (R : Region M X W) (y : X → W) (source : M → Bool) (steps : M → ℕ) : Prop :=
  ∀ m, steps m ≤ (R.stocks y (m,source m)).card

theorem Fits.compatible (ok : R.Fits r target source) (hy : r.word (r.read y) = y) :
    R.Compatible target y source := by
  intro m x hx
  by_cases hs : x ∈ r.sites (.inl m)
  · have a := hs
    rw [ok.sites,R.stock_mem] at a
    have eq := congrFun hy x
    rw [Frame.word,put_mem _ _ _ _ r.dis _ hs,ok.hi,ok.lo] at eq
    split at eq
    · exact Or.inr ⟨eq.symm,a.2⟩
    exact Or.inl (eq.symm.trans a.2.symm)
  exact Or.inl (ok.keep hy m hx hs)

theorem Fits.enough (ok : R.Fits r target source)
    {e : Ends p q β D S} {σ : RowMap J β p q} {w : Slot J p q → D × S}
    (hy : r.allowed e σ w y) : R.Enough y source r.steps := by
  intro m
  have h : (r.read y (.inl m)).card = r.steps m := hy.2 (.inl m)
  rw [ok.source_stock hy.1 m,← h]
  exact card_le_card subset_union_left

#print axioms Fits.compatible
#print axioms Fits.enough
#print axioms stock_mem
#print axioms disjoint
#print axioms Fits.keep
#print axioms Fits.source_stock
#print axioms Fits.opposite_stock
#print axioms observed_of_allowed
end Region
end
end Reversal.Stock
