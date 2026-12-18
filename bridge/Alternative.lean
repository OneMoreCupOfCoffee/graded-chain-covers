import Span
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation

/-!
A finite alternative for a specified rank displacement.
When there is no edge law, a strictly increasing test on the cut
exists with positive pairing. The rank moment converts affine
separation of the convex hull to homogeneous separation.
-/
namespace Flux
open Finset
universe u v
variable {A : Type u} {E : Type v} [Fintype A] [DecidableEq A] [Fintype E]

noncomputable def edge (lo hi : E → A) (e : E) (a : A) : ℝ :=
  (if lo e = a then 1 else 0) - (if hi e = a then 1 else 0)

def Law (lo hi : E → A) (d : A → ℝ) : Prop :=
  ∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = 1 ∧
    ∀ a, d a = ∑ e, p e * edge lo hi e a

omit [Fintype A] in
theorem hull_law (lo hi : E → A) (d : A → ℝ) :
    d ∈ convexHull ℝ (Set.range (edge lo hi)) ↔ Law lo hi d := by
  classical
  constructor
  · rw [convexHull_range_eq_exists_affineCombination]
    rintro ⟨s,w,hw,hs,h⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at h
    refine ⟨fun e => if e ∈ s then w e else 0, fun e => ?_, ?_, ?_⟩
    · dsimp only
      split
      · exact hw _ ‹_›
      · exact le_rfl
    · simpa [← sum_filter] using hs
    · intro a
      rw [← h, Finset.sum_apply]
      simp [ite_mul]
  · rintro ⟨p,hp,hm,hd⟩
    apply mem_convexHull_of_exists_fintype p (edge lo hi) hp hm (Set.mem_range_self)
    funext a
    simpa [Finset.sum_apply] using (hd a).symm

theorem separate_law (lo hi : E → A) (d z : A → ℝ)
    (unit : ∀ e, z (hi e) - z (lo e) = 1)
    (moment : (∑ a, d a * z a) = -1)
    (fail : ¬ Law lo hi d) :
    ∃ h : A → ℝ, (∀ e, h (lo e) < h (hi e)) ∧ 0 < ∑ a, h a * d a := by
  have hout : d ∉ convexHull ℝ (Set.range (edge lo hi)) :=
    mt (hull_law lo hi d).mp fail
  obtain ⟨f,t,hf,hd⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((Set.finite_range (edge lo hi)).isClosed_convexHull ℝ) hout
  let b (a x : A) : ℝ := if a = x then 1 else 0
  have expand : (∑ a, d a • b a) = d := by
    funext x
    simp [b, Finset.sum_apply]
  have pairing : (∑ a, f (b a) * d a) = f d := by
    conv => rhs; rw [← expand, map_sum]
    exact sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨fun a => f (b a) + t * z a, ?_, ?_⟩
  · intro e
    have lt := hf _ (subset_convexHull ℝ _ (Set.mem_range_self (f := edge lo hi) e))
    have diff : edge lo hi e = b (lo e) - b (hi e) := rfl
    rw [diff,map_sub] at lt
    linarith only [lt, congrArg (t * ·) (unit e)]
  · have aux : (∑ a, t * z a * d a) = t * (-1) := by
      rw [← moment, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    simp only [add_mul, sum_add_distrib, pairing, aux]
    linarith only [hd]

theorem law_iff (lo hi : E → A) (d z : A → ℝ)
    (unit : ∀ e, z (hi e) - z (lo e) = 1)
    (moment : (∑ a, d a * z a) = -1) :
    Law lo hi d ↔
    ∀ h : A → ℝ, (∀ e, h (lo e) ≤ h (hi e)) → (∑ a, h a * d a) ≤ 0 := by
  constructor
  · rintro ⟨p,hp,_,hm⟩ h hh
    exact edge_nonpositive lo hi p hp d h hm hh
  · intro h
    by_contra hn
    obtain ⟨g,hg,pos⟩ := separate_law lo hi d z unit moment hn
    exact pos.not_ge (h g fun e => (hg e).le)

/-- The gap-constrained minimum of the squared norm recognizes the
exact edge law. For a feasible law equality requires g = -d. -/
theorem law_lower (lo hi : E → A) (d g : A → ℝ) (law : Law lo hi d)
    (gap : ∀ e, (∑ a, d a ^ 2) ≤ g (hi e) - g (lo e)) :
    (∑ a, (-d a)^2) + (∑ a, (g a + d a)^2) ≤ ∑ a, (g a)^2 := by
  obtain ⟨p,hp,mass,realize⟩ := law
  have bound : (∑ a, g a * d a) ≤ -(∑ a, d a ^ 2) := by
    calc
      _ = ∑ e, p e * (∑ a, g a * edge lo hi e a) := by
        have eq : d = D (edge lo hi) p := funext realize
        rw [eq,dot_D]
      _ ≤ ∑ e, p e * (-(∑ a, d a ^ 2)) := by
        refine sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left ?_ (hp e))
        simp [edge, mul_sub, sum_sub_distrib]
        linarith only [gap e]
      _ = _ := by rw [← sum_mul, mass, one_mul]
  have calc_sq : (∑ a, (g a + d a)^2) =
      (∑ a, g a ^ 2) + 2 * (∑ a, g a * d a) + (∑ a, d a ^ 2) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  simp only [neg_sq]
  linarith only [calc_sq,bound]

/- The baseline score really is admissible for the minimization. -/
omit [Fintype E] [DecidableEq A] in
theorem baseline_gap {J : Type*} [Fintype J] [DecidableEq J]
    (z : A → J → ℝ) (j : J) (lo hi : E → A)
    (step : ∀ e k, z (hi e) k - z (lo e) k = if j = k then 1 else 0)
    (d : A → ℝ) (c : J → ℝ) (span : ∀ a, d a = ∑ k, c k * z a k)
    (dual : ∀ k, (∑ a, d a * z a k) = if j = k then -1 else 0) (e : E) :
    ∑ a, d a ^ 2 = -d (hi e) - -d (lo e) := by
  have same (k : J) : (∑ a, d a * z a k) = z (lo e) k - z (hi e) k := by
    rw [dual, ← neg_sub (z (hi e) k), step]
    split <;> simp
  calc
    _ = ∑ a, d a * D (fun k x => z x k) c a := by
      refine sum_congr rfl fun a _ => ?_
      rw [sq, ← show d a = D (fun k x => z x k) c a from span a]
    _ = d (lo e) - d (hi e) := by
      rw [dot_D, span (lo e), span (hi e)]
      simp only [same, mul_sub, sum_sub_distrib]
    _ = _ := by ring

theorem law_iff_min {J : Type*} [Fintype J] [DecidableEq J]
    (z : A → J → ℝ) (j : J) (lo hi : E → A)
    (step : ∀ e k, z (hi e) k - z (lo e) k = if j = k then 1 else 0)
    (d : A → ℝ) (c : J → ℝ) (span : ∀ a, d a = ∑ k, c k * z a k)
    (dual : ∀ k, (∑ a, d a * z a k) = if j = k then -1 else 0) :
    Law lo hi d ↔ ∀ g : A → ℝ,
      (∀ e, (∑ a, d a ^ 2) ≤ g (hi e) - g (lo e)) →
      (∑ a, (-d a)^2) ≤ ∑ a, (g a)^2 := by
  constructor
  · intro law g gap
    exact le_trans (le_add_of_nonneg_right (sum_nonneg fun a _ => sq_nonneg _))
      (law_lower lo hi d g law gap)
  · intro min
    by_contra fail
    obtain ⟨h,hh,hpos⟩ := separate_law lo hi d (fun a => z a j)
      (fun e => by simpa using step e j) (by simpa using dual j) fail
    obtain ⟨t,_,hlt,hgap⟩ :=
      certificate z j lo hi step d h c span dual (fun e => (hh e).le) hpos
    exact hlt.not_ge (min _ hgap)

#print axioms baseline_gap
#print axioms law_lower
#print axioms law_iff_min
#print axioms hull_law
#print axioms separate_law
#print axioms law_iff
end Flux
