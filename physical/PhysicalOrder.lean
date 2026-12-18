import Sight

/-!
Compare two visible words by reading one cut at a time. Every varying
site belongs to a single cut. At that cut all ordinary slots agree on
one direction, and the signed marker visits respect it. At two different
cuts at least one of the read values at a given site is unchanged.
-/
namespace Reversal.Experiment
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H P : Type} {K : ℕ}

/-- All sites on which this cut may change a letter. -/
def attached (a : Experiment X W G J β D S H K) (z : Trial X W J β D S K)
    (j : J) (x : X) : Prop :=
  (∃ i : Place J K, i.1 = j ∧ x ∈ (a.ticket z i).row) ∨ (∃ m : J × H, m.1 = j ∧ x ∈ a.markers.sites m)

variable [LinearOrder J] [PartialOrder P]

def OneCut (read : W → J → P) (i : J) (u v : W) : Prop :=
  ∀ j, read u j ≤ read v j ∧ (i ≠ j → read u j = read v j)

structure Coherent (a : Experiment X W G J β D S H K) (read : W → J → P) : Prop where
  mono : ∀ w, Monotone (read w)
  ordinary : ∀ (i : Place J K) b d, OneCut read i.1 (a.T i b d).lo (a.T i b d).hi
  marker : ∀ m : J × H, OneCut read m.1 (a.markers.letter m false) (a.markers.letter m true)

namespace Sight
variable [AddCommGroup H] {a : Experiment X W G J β D S H K}
  {z : Trial X W J β D S K} {ω : MarkerDraw (a.markers.stocks z.2.2.1)}
  {c d : Address J K} {u v : X → W} {read : W → J → P}

private theorem on_cut (ok : a.Coherent read) (hu : a.Sight z ω c u) (hv : a.Sight z ω d v)
    {j : J} (le : (c j).val ≤ (d j).val)
    (step : ∀ i : Place J K, i.1 = j → (a.ticket z i).step u v) :
    ∀ x, a.attached z j x → OneCut read j (u x) (v x) := by
  intro x hx
  rcases hx with ⟨i,rfl,hx⟩ | ⟨m,rfl,hx⟩
  · rcases step i rfl x hx with eq|⟨lo,hi⟩
    · rw [eq]
      exact fun _ => ⟨le_rfl,fun _ => rfl⟩
    rw [lo,hi]
    exact ok.ordinary i _ _
  have compare := a.markers.advance_order z.2.2.1 ω m
    (Stock.signed_order (a.hash z.1 z.2.1) c d m le) x
  rw [hu.marker m x hx,hv.marker m x hx] at compare
  rcases compare with eq|⟨lo,hi⟩
  · rw [eq]
    exact fun _ => ⟨le_rfl,fun _ => rfl⟩
  rw [lo,hi]
  exact ok.marker m

theorem direction (ord : a.table.Ordered) (ok : a.Coherent read)
    (hu : a.Sight z ω c u) (hv : a.Sight z ω d v) (j : J) :
    (∀ x, a.attached z j x → OneCut read j (u x) (v x)) ∨
    (∀ x, a.attached z j x → OneCut read j (v x) (u x)) := by
  have uniq : ∀ i k : Place J K, i.1 = k.1 →
      (a.ticket z i).slot = (a.ticket z k).slot → i = k := by
    intro i k eq e
    rw [a.indexes,a.indexes] at e
    exact Prod.ext eq (Subtype.ext e)
  rcases Piece.Ticket.compare_slots Prod.fst (a.ticket z) uniq
      (seeds := fun i => (z.2.1 i).2) (peaks := z.2.2.2)
      (left := fun j => (c j).val) (right := fun j => (d j).val)
      ord hu.ordinary hv.ordinary j with ⟨le,h⟩|⟨le,h⟩
  · exact Or.inl (on_cut ok hu hv le h)
  exact Or.inr (on_cut ok hv hu le h)

theorem at_most_one (ord : a.table.Ordered) (ok : a.Coherent read)
    (hu : a.Sight z ω c u) (hv : a.Sight z ω d v) (x : X) :
    u x = v x ∨ ∃ i, a.attached z i x ∧ ∀ j, i ≠ j → read (u x) j = read (v x) j := by
  by_cases h : ∃ i, a.attached z i x
  · obtain ⟨i,hi⟩ := h
    right
    refine ⟨i,hi,?_⟩
    rcases direction ord ok hu hv i with le|ge
    · exact fun j => (le x hi j).2
    exact fun j ne => ((ge x hi j).2 ne).symm
  have hm : ∀ m, x ∉ a.markers.sites m :=
    fun m hx => h ⟨m.1,Or.inr ⟨m,rfl,hx⟩⟩
  have ho : ∀ i, x ∉ (a.ticket z i).row :=
    fun i hx => h ⟨i.1,Or.inl ⟨i,rfl,hx⟩⟩
  exact Or.inl ((hu.frozen x hm ho).symm.trans (hv.frozen x hm ho))

private theorem extend_direction (ord : a.table.Ordered) (ok : a.Coherent read)
    (hu : a.Sight z ω c u) (hv : a.Sight z ω d v) {j : J}
    (le : ∀ x, a.attached z j x → OneCut read j (u x) (v x)) :
    ∀ x, read (u x) j ≤ read (v x) j := by
  intro x
  rcases at_most_one ord ok hu hv x with eq|⟨i,hi,off⟩
  · rw [eq]
  by_cases h : i = j
  · subst i
    exact (le x hi j).1
  exact (off j h).le

theorem nested (ord : a.table.Ordered) (ok : a.Coherent read)
    (hu : a.Sight z ω c u) (hv : a.Sight z ω d v) (j : J) :
    (∀ x, read (u x) j ≤ read (v x) j) ∨ (∀ x, read (v x) j ≤ read (u x) j) := by
  rcases direction ord ok hu hv j with le|ge
  · exact Or.inl (extend_direction ord ok hu hv le)
  exact Or.inr (extend_direction ord ok hv hu ge)

theorem cross (ord : a.table.Ordered) (ok : a.Coherent read)
    (hu : a.Sight z ω c u) (hv : a.Sight z ω d v) {j k : J} (lt : j < k) :
    ∀ x, read (u x) j ≤ read (v x) k := by
  intro x
  rcases at_most_one ord ok hu hv x with eq|⟨i,_,off⟩
  · rw [eq]
    exact ok.mono _ lt.le
  by_cases h : i = j
  · rw [← off k (h.symm ▸ lt.ne)]
    exact ok.mono _ lt.le
  rw [off j h]
  exact ok.mono _ lt.le

#print axioms direction
#print axioms at_most_one
#print axioms nested
#print axioms cross
end Sight
end
end Reversal.Experiment
