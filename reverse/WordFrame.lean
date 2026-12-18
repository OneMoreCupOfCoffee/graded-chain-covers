import InverseBox
import Recovery

/-!
Read an anchor candidate directly as a word. Require the inactive
letters, the allowed pair on each assigned site, and the initial
sizes. The inverse sum will range over the entire anchor layer.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {M J X W G β D S : Type} [DecidableEq X] {p q : ℕ}

structure Frame (M J X W : Type) (p q : ℕ) [DecidableEq X] extends Box M J X p q where
  base : X → W
  lo : Band M J p q → W
  hi : Band M J p q → W
  dis : ∀ i j, i ≠ j → Disjoint (sites i) (sites j)
  distinct : ∀ i, lo i ≠ hi i

namespace Frame
variable (a : Frame M J X W p q)

def read (y : X → W) (i : Band M J p q) : Finset X :=
  (a.sites i).filter (fun x => y x = a.hi i)

def word (c : Band M J p q → Finset X) : X → W := put a.base a.sites a.lo a.hi c

theorem read_word {c : Band M J p q → Finset X} (h : ∀ i, c i ⊆ a.sites i) :
    a.read (a.word c) = c := by
  funext i
  ext x
  by_cases hx : x ∈ a.sites i
  · rw [read,Finset.mem_filter,word,put_mem a.base a.sites a.lo a.hi a.dis c hx,and_iff_right hx]
    split
    · exact iff_of_true rfl ‹_›
    exact iff_of_false (a.distinct i) ‹_›
  exact iff_of_false (fun m => hx (mem_filter.mp m).1) (fun m => hx (h i m))

variable [Fintype M] [Fintype J] (e : Ends p q β D S) (σ : RowMap J β p q)
  (w : Slot J p q → D × S)

/-- Tested in the forward direction. The word is read before any draws. -/
def allowed (y : X → W) : Prop :=
  a.word (a.read y) = y ∧ ∀ i, (a.read y i).card = a.width e σ w i

def weight (y : X → W) : ℝ :=
  if a.allowed e σ w y then ∏ i, a.chance e σ w i (a.read y i) else 0

theorem weight_nn (y : X → W) : 0 ≤ a.weight e σ w y := by
  unfold weight
  split
  · apply prod_nonneg
    rintro (m | j | k | k) _
    · exact marker_nonneg _ _ _
    · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · exact (e.moved _ _).nn _ _
    exact (e.kept _ _).nn _ _
  exact le_rfl

theorem allowed_iff (y : X → W) :
    a.allowed e σ w y ↔ y ∈ (a.starts e σ w).image a.word := by
  constructor
  · rintro ⟨eq,sz⟩
    exact mem_image.mpr ⟨a.read y,(a.mem_starts e σ w _).mpr
      (fun i => ⟨filter_subset _ _,sz i⟩),eq⟩
  intro h
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  have good := (a.mem_starts e σ w c).mp hc
  unfold allowed
  rw [a.read_word (fun i => (good i).1)]
  exact ⟨rfl,fun i => (good i).2⟩

theorem full_sum (U : Finset (X → W)) (gate : (X → W) → Prop)
    (ok : ∀ c ∈ a.starts e σ w, a.word c ∈ U ∧ gate (a.word c))
    (fit : a.fits e σ w) :
    (∑ y ∈ U, if gate y then a.weight e σ w y else 0) =
      a.mark * a.central * e.factor σ w := by
  let V := (a.starts e σ w).image a.word
  have sub : V ⊆ U := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    exact (ok c hc).1
  have inj : Set.InjOn a.word ↑(a.starts e σ w) := by
    apply (put_injOn a.base a.sites a.lo a.hi a.dis a.distinct).mono
    exact fun c hc i => ((a.mem_starts e σ w c).mp hc i).1
  rw [← sum_subset sub (by
    intro y _ out
    rw [weight,ite_eq_right (mt (a.allowed_iff e σ w y).mp out)]
    simp)]
  unfold V
  rw [sum_image inj,← a.box_sum e σ w fit]
  apply sum_congr rfl
  intro c hc
  have al := (a.allowed_iff e σ w (a.word c)).mpr (mem_image_of_mem a.word hc)
  rw [ite_eq_left (ok c hc).2,weight,ite_eq_left al,
    a.read_word (fun i => ((a.mem_starts e σ w c).mp hc i).1)]

#print axioms read_word
#print axioms weight_nn
#print axioms allowed_iff
#print axioms full_sum
end Frame
end
end Reversal
