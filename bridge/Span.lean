import Flux
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A monotone test obstructs a prescribed low-minus-high displacement.
The existence of a nonnegative edge representation is independent of
the algebraic calculation of the rank moments.
-/
namespace Flux
open Finset
universe u v w
variable {A : Type u} {J : Type v} {E : Type w} [Fintype A] [Fintype J]

/-- With dual vectors available, invariance of overlap on rank fibres
forces the tested vector to be a linear combination of the ranks.
Compare each point mass with the corresponding dual combination. -/
theorem span_necessary [DecidableEq J] (z : A → J → ℝ) (d : J → A → ℝ)
    (dual : ∀ j k, (∑ a, d j a * z a k) = if j = k then -1 else 0)
    (h : A → ℝ)
    (inv : ∀ v w : A → ℝ, (∀ k, (∑ a, v a * z a k) = ∑ a, w a * z a k) →
      (∑ a, v a * h a) = ∑ a, w a * h a) :
    ∃ c : J → ℝ, ∀ a, h a = ∑ k, c k * z a k := by
  classical
  refine ⟨fun k => -(∑ x, h x * d k x), ?_⟩
  intro a
  let p := fun k => -z a k
  let v := fun x => if x = a then (1 : ℝ) else 0
  have heq (k : J) : (∑ x, v x * z x k) = ∑ x, D d p x * z x k := by
    rw [ranks_D z d dual p k]
    simp [v, p]
  calc
    _ = ∑ x, v x * h x := by simp [v]
    _ = ∑ x, D d p x * h x := inv v _ heq
    _ = ∑ x, h x * D d p x := sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [dot_D]
      exact sum_congr rfl (fun k _ => by unfold p; ring)

/-- The reverse implication does not require a dual basis. -/
theorem span_sufficient (z : A → J → ℝ) (c : J → ℝ) (h : A → ℝ)
    (span : ∀ a, h a = ∑ k, c k * z a k)
    (v w : A → ℝ) (same : ∀ k, (∑ a, v a * z a k) = ∑ a, w a * z a k) :
    (∑ a, v a * h a) = ∑ a, w a * h a := by
  have hh : h = D (fun k a => z a k) c := funext span
  rw [hh, dot_D, dot_D]
  simp only [same]

/-- A positive monotone score excludes every nonnegative edge
representation. Normalization is unnecessary for this implication. -/
theorem edge_nonpositive [Fintype E] [DecidableEq A] (lo hi : E → A)
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e) (d h : A → ℝ)
    (mean : ∀ a, d a = ∑ e, p e *
      ((if lo e = a then 1 else 0) - (if hi e = a then 1 else 0)))
    (mono : ∀ e, h (lo e) ≤ h (hi e)) : (∑ a, h a * d a) ≤ 0 := by
  let f (e : E) (a : A) : ℝ :=
    (if lo e = a then 1 else 0) - (if hi e = a then 1 else 0)
  have hd : d = D f p := funext mean
  rw [hd, dot_D]
  apply sum_nonpos
  intro e _
  apply mul_nonpos_of_nonneg_of_nonpos (hp e)
  simpa [f, mul_sub, sum_sub_distrib] using sub_nonpos.mpr (mono e)

omit [Fintype J] in
/-- An edge probability distribution on cut j gives the required dual
moments, whether or not its mean lies in the span. -/
theorem edge_ranks [Fintype E] [DecidableEq A] [DecidableEq J]
    (z : A → J → ℝ) (j : J) (lo hi : E → A)
    (step : ∀ e k, z (hi e) k - z (lo e) k = if j = k then 1 else 0)
    (p : E → ℝ) (mass : (∑ e, p e) = 1) (d : A → ℝ)
    (mean : ∀ a, d a = ∑ e, p e *
      ((if lo e = a then 1 else 0) - (if hi e = a then 1 else 0)))
    (k : J) : (∑ a, d a * z a k) = if j = k then -1 else 0 := by
  let f (e : E) (a : A) : ℝ :=
    (if lo e = a then 1 else 0) - (if hi e = a then 1 else 0)
  have hd : d = D f p := funext mean
  calc
    _ = ∑ a, z a k * d a := sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ e, p e * (if j = k then -1 else 0) := by
      rw [hd, dot_D]
      refine sum_congr rfl fun e _ => congrArg (p e * ·) ?_
      simp [f, mul_sub, sum_sub_distrib, ← neg_sub (z (hi e) k), step]
      split <;> simp
    _ = _ := by rw [← sum_mul, mass, one_mul]

/-- An explicit small step along any strictly positive test lowers
the sum of squares of the negative displacement. -/
theorem descent (d h : A → ℝ) (test : 0 < ∑ a, h a * d a) :
    ∃ t : ℝ, 0 < t ∧
      (∑ a, (-d a + t * h a)^2) < ∑ a, (-d a)^2 := by
  let b := ∑ a, h a * d a
  let s := ∑ a, h a ^ 2
  have hs : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 < b := test
  have hs' : 0 < s + 1 := by linarith
  let t := b / (s + 1)
  have ht : 0 < t := div_pos hb hs'
  have ht' : t * (s + 1) = b := div_mul_cancel₀ _ hs'.ne'
  have neg : t * s < 2 * b := by linarith only [ht', hb, ht]
  refine ⟨t, ht, ?_⟩
  calc
    _ = ∑ a, ((-d a)^2 - (2*t) * (h a * d a) + t^2 * h a^2) :=
      sum_congr rfl fun _ _ => by ring
    _ = (∑ a, (-d a)^2) - (2*t) * b + t^2 * s := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    _ < _ := by linarith only [mul_lt_mul_of_pos_left neg ht]

/-- For a prescribed rank-span vector, each cut edge has the same
baseline gap, equal to the squared norm of d. A positive monotone
test permits a strictly smaller norm without shrinking any gap. -/
theorem certificate [DecidableEq J] (z : A → J → ℝ) (j : J) (lo hi : E → A)
    (step : ∀ e k, z (hi e) k - z (lo e) k = if j = k then 1 else 0)
    (d h : A → ℝ) (c : J → ℝ) (span : ∀ a, d a = ∑ k, c k * z a k)
    (dual : ∀ k, (∑ a, d a * z a k) = if j = k then -1 else 0)
    (mono : ∀ e, h (lo e) ≤ h (hi e)) (test : 0 < ∑ a, h a * d a) :
    ∃ t : ℝ, 0 < t ∧ (∑ a, (-d a + t * h a)^2) < (∑ a, (-d a)^2) ∧
      ∀ e, (∑ a, d a^2) ≤ (-d (hi e) + t * h (hi e)) - (-d (lo e) + t * h (lo e)) := by
  obtain ⟨t, ht, hdesc⟩ := descent d h test
  refine ⟨t, ht, hdesc, ?_⟩
  intro e
  have same (k : J) : (∑ a, d a * z a k) = z (lo e) k - z (hi e) k := by
    rw [dual, ← neg_sub (z (hi e) k), step]
    split <;> simp
  have norm : (∑ a, d a^2) = d (lo e) - d (hi e) := by
    calc
      _ = ∑ a, d a * D (fun k x => z x k) c a := by
        refine sum_congr rfl fun a _ => ?_
        rw [sq, ← show d a = D (fun k x => z x k) c a from span a]
      _ = _ := by
        rw [dot_D, span (lo e), span (hi e)]
        simp only [same, mul_sub, sum_sub_distrib]
  rw [norm]
  linarith only [mul_le_mul_of_nonneg_left (mono e) ht.le]

#print axioms certificate
#print axioms span_necessary
#print axioms span_sufficient
#print axioms edge_nonpositive
#print axioms edge_ranks
#print axioms descent
end Flux
