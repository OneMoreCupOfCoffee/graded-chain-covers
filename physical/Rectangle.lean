import TaggedCost

/-! Cost of one rectangular family of observations. Each cut can
choose its own sites and its own interval of allowed counts. Windows
may overlap in sites. Upper and lower states on successive cuts must
respect their order even for different choices. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] {r : ℕ}

structure Rectangle (X P : Type) [PartialOrder P] (r : ℕ) where
  band : Fin r → Piece.Window X
  valid : ∀ j, (band j).valid
  low : Fin r → X → P
  high : Fin r → X → P
  rise : ∀ j, low j ≤ high j
  cross : ∀ j k, j < k → high j ≤ low k

namespace Rectangle
variable (R : Rectangle X P r)

def point (j : Fin r) (a : Finset X) (x : X) := if x ∈ a then R.high j x else R.low j x

def inside (y : X → W r P) : Prop :=
  ∀ j, ∃ a, (R.band j).contains a ∧ transpose y j = R.point j a

def fee := ∏ j, (R.band j).sites.card.choose (R.band j).peak

abbrev Index := ∀ j, ↥(R.band j).peaks

theorem number : Fintype.card R.Index = R.fee := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe,Piece.Window.peak_card,fee]

theorem mono (j : Fin r) {a b : Finset X} (sub : a ⊆ b) : R.point j a ≤ R.point j b := by
  intro x
  unfold point
  split
  next h => rw [ite_eq_left (sub h)]
  split
  · exact R.rise j x
  exact le_rfl

theorem before {j k : Fin r} (lt : j < k) (a b : Finset X) :
    R.point j a ≤ R.point k b := by
  intro x
  apply le_trans _ (le_trans (R.cross j k lt x) _)
  · unfold point
    split
    · exact le_rfl
    exact R.rise j x
  unfold point
  split
  · exact R.rise k x
  exact le_rfl

variable {S : Type} (T : Piece.Table X S) (s : S)

def piece (c : R.Index) : Finset (X → Fin r × P) :=
  univ.biUnion fun j : Fin r =>
    (((R.band j).sites.powerset.filter fun a => (R.band j).contains a ∧
      T.owner (R.band j) s a = (c j).val).image fun a x => (j,R.point j a x))

theorem member {c : R.Index} {f : X → Fin r × P} :
    f ∈ R.piece T s c ↔ ∃ j a, (R.band j).contains a ∧
      T.owner (R.band j) s a = (c j).val ∧ (fun x => (j,R.point j a x)) = f := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨a,ha,e⟩ := mem_image.mp hj
    obtain ⟨_,i,o⟩ := mem_filter.mp ha
    exact ⟨j,a,i,o,e⟩
  rintro ⟨j,a,i,o,e⟩
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr
    ⟨a,mem_filter.mpr ⟨mem_powerset.mpr i.1,i,o⟩,e⟩⟩

theorem ordered (ord : T.Ordered) (c : R.Index) : Chain (R.piece T s c) := by
  intro f hf g hg
  obtain ⟨j,a,i,o,rfl⟩ := (R.member T s).mp hf
  obtain ⟨k,b,i',o',rfl⟩ := (R.member T s).mp hg
  rcases lt_trichotomy j k with h|h|h
  · exact Or.inl fun x => ⟨h.le,R.before h a b x⟩
  · subst k
    rcases ord.nested _ (R.valid j) s a b i i' (o.trans o'.symm) with ab|ba
    · exact Or.inl fun x => ⟨le_rfl,R.mono j ab x⟩
    exact Or.inr fun x => ⟨le_rfl,R.mono j ba x⟩
  exact Or.inr fun x => ⟨h.le,R.before h b a x⟩

theorem hit {y : X → W r P} (inR : R.inside y) :
    ∃ c : R.Index, ∀ j, tagged y j ∈ R.piece T s c := by
  choose a good eq using inR
  refine ⟨fun j => ⟨T.owner _ s (a j),T.mem _ (R.valid j) _ _ (good j).1 (good j).2⟩,?_⟩
  intro j
  exact (R.member T s).mpr ⟨j,a j,good j,rfl,funext fun x =>
    Prod.ext rfl (congrFun (eq j).symm x)⟩

#print axioms number
#print axioms mono
#print axioms before
#print axioms member
#print axioms ordered
#print axioms hit
end Rectangle
end
end Tickets.Deck.Space
