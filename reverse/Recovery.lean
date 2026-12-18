import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Module.Basic

/-!
A finite family of disjoint active blocks recovers an actual word from
its high-site subsets. Any additive score with constant block increments
therefore changes by the signed count differences. This includes scores
valued in a product of rank and residue groups.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X W R : Type} [DecidableEq X]

/-- On a block, write its high or low letter. Preserve the base word
outside the blocks. Disjointness guarantees the block choice is unique. -/
def put (base : X → W) (blocks : R → Finset X) (lo hi : R → W)
    (c : R → Finset X) (x : X) : W :=
  if h : ∃ i, x ∈ blocks i then
    if x ∈ c h.choose then hi h.choose else lo h.choose
  else base x

variable (base : X → W) (blocks : R → Finset X) (lo hi : R → W)
    (dis : ∀ i j, i ≠ j → Disjoint (blocks i) (blocks j))

include dis in
theorem put_mem (c : R → Finset X) {i : R} {x : X} (hx : x ∈ blocks i) :
    put base blocks lo hi c x = if x ∈ c i then hi i else lo i := by
  have h : ∃ j, x ∈ blocks j := ⟨i,hx⟩
  have e : h.choose = i := by
    by_contra ne
    exact disjoint_left.mp (dis h.choose i ne) h.choose_spec hx
  rw [put,dite_eq_left h,e]

theorem put_out (c : R → Finset X) {x : X} (hx : ¬ ∃ i, x ∈ blocks i) :
    put base blocks lo hi c x = base x := by
  rw [put,dite_eq_right hx]

include dis in
theorem put_injOn (distinct : ∀ i, lo i ≠ hi i) :
    Set.InjOn (put base blocks lo hi) {c | ∀ i, c i ⊆ blocks i} := by
  intro c hc c' hc' eq
  funext i
  ext x
  by_cases m : x ∈ blocks i
  · have vals := congrFun eq x
    rw [put_mem base blocks lo hi dis c m,put_mem base blocks lo hi dis c' m] at vals
    by_cases p : x ∈ c i <;> by_cases q : x ∈ c' i <;>
      simp [p,q,distinct i,(distinct i).symm] at vals ⊢
  exact iff_of_false (fun h => m (hc i h)) (fun h => m (hc' i h))

variable [Fintype X] [Fintype R] {G : Type} [AddCommGroup G]
    (a : X → W → G) (d : R → G)
    (step : ∀ i, ∀ x ∈ blocks i, a x (hi i) - a x (lo i) = d i)

include dis step in
theorem put_gain {c : R → Finset X} (hc : ∀ i, c i ⊆ blocks i) :
    (∑ x, a x (put base blocks lo hi c x)) -
      (∑ x, a x (put base blocks lo hi (fun _ => ∅) x)) =
        ∑ i, (c i).card • d i := by
  have local_gain (x : X) :
      a x (put base blocks lo hi c x) - a x (put base blocks lo hi (fun _ => ∅) x) =
        ∑ i, if x ∈ c i then d i else 0 := by
    by_cases m : ∃ i, x ∈ blocks i
    · obtain ⟨i,mi⟩ := m
      rw [put_mem base blocks lo hi dis c mi,
        put_mem base blocks lo hi dis (fun _ => ∅) mi,sum_eq_single i]
      · by_cases p : x ∈ c i <;> simp [p,step i x mi]
      · intro j _ ne
        exact ite_eq_right (fun h => disjoint_left.mp (dis j i ne) (hc j h) mi)
      exact fun h => (h (mem_univ i)).elim
    rw [put_out base blocks lo hi c m,put_out base blocks lo hi (fun _ => ∅) m,sub_self]
    exact (sum_eq_zero fun i _ => ite_eq_right (fun h => m ⟨i,hc i h⟩)).symm
  rw [← sum_sub_distrib,sum_congr rfl (fun x _ => local_gain x),sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show univ.filter (fun x => x ∈ c i) = c i by ext; simp,sum_const]

include dis step in
theorem put_score {c c' : R → Finset X} (hc : ∀ i, c i ⊆ blocks i)
    (hc' : ∀ i, c' i ⊆ blocks i) :
    (∑ x, a x (put base blocks lo hi c x)) - (∑ x, a x (put base blocks lo hi c' x)) =
      ∑ i, ((c i).card - (c' i).card : ℤ) • d i := by
  rw [← sub_sub_sub_cancel_right _ _ (∑ x, a x (put base blocks lo hi (fun _ => ∅) x)),
      put_gain base blocks lo hi dis a d step hc,put_gain base blocks lo hi dis a d step hc',
      ← sum_sub_distrib]
  simp only [sub_smul,natCast_zsmul]

#print axioms put_mem
#print axioms put_out
#print axioms put_injOn
#print axioms put_gain
#print axioms put_score
end
end Reversal
