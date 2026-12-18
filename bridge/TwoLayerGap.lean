import Fractional
import Mathlib.Tactic.Ring

/-!
Finite lower bound from two rank layers. We assign a weight in [0,2]
to every observation. A common chain can collect at most two in total.
The fourth moments pay for truncating an affine test. No distribution
or asymptotic approximation is used in these inequalities.
-/
namespace TwoLayerGap
open Finset
open scoped Classical
noncomputable section

def clip (x : ℝ) := max 0 (min 2 (1+x))

theorem nonneg (x : ℝ) : 0 ≤ clip x := le_max_left _ _

theorem cap (x : ℝ) : clip x ≤ 2 :=
  max_le (by norm_num) (min_le_left _ _)

theorem lower (x : ℝ) : 1 + x - x^4 ≤ clip x := by
  refine le_trans (le_min ?_ ?_) (le_max_right _ _)
  · nlinarith only [sq_nonneg (x^2-1), sq_nonneg (x-1), sq_nonneg (x^2)]
  · nlinarith only [sq_nonneg (x^2)]

theorem pair (x y : ℝ) (h : x+y ≤ 0) : clip x + clip y ≤ 2 := by
  have bound (z : ℝ) (hz : 0 ≤ 1+z) : clip z ≤ 1+z := max_le hz (min_le_right _ _)
  have vanish (z : ℝ) (hz : ¬ 0 ≤ 1+z) : clip z ≤ 0 :=
    max_le le_rfl ((min_le_right _ _).trans (le_of_not_ge hz))
  by_cases hx : 0 ≤ 1+x
  · by_cases hy : 0 ≤ 1+y
    · linarith only [bound x hx,bound y hy,h]
    · linarith only [cap x,vanish y hy]
  · linarith only [vanish x hx,cap y]

variable {T I : Type*} [Fintype I]

theorem sum_lower (S : Finset T) (X : T → ℝ) (t : ℝ) :
    (S.card : ℝ) + t * (∑ x ∈ S, X x) - t^4 * (∑ x ∈ S, X x ^ 4)
      ≤ ∑ x ∈ S, clip (t * X x) := by
  have h := sum_le_sum (s := S) (fun x _ => lower (t * X x))
  simpa only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one,
    mul_pow, ← mul_sum] using h

theorem small (S : Finset T) (h : ∀ a ∈ S, ∀ b ∈ S, a = b) :
    S = ∅ ∨ ∃ a, S = {a} := by
  rcases S.eq_empty_or_nonempty with e | ⟨a,ha⟩
  · exact Or.inl e
  right
  refine ⟨a,?_⟩
  ext b
  rw [mem_singleton]
  exact ⟨fun hb => h b hb a ha, fun e => e.symm ▸ ha⟩

theorem joint_cap (A B : Finset T) (X Y : T → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x = y) (hb : ∀ x ∈ B, ∀ y ∈ B, x = y)
    (hab : ∀ x ∈ A, ∀ y ∈ B, X x + Y y ≤ 0) :
    (∑ x ∈ A, clip (t * X x)) + (∑ y ∈ B, clip (t * Y y)) ≤ 2 := by
  rcases small A ha with rfl | ⟨a,rfl⟩ <;> rcases small B hb with rfl | ⟨b,rfl⟩
  · simp
  · simpa using cap (t * Y b)
  · simpa using cap (t * X a)
  · rw [sum_singleton,sum_singleton]
    apply pair
    rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos ht (hab a (mem_singleton_self _) b (mem_singleton_self _))

theorem pay (A : Finset T) (X : T → ℝ) (t : ℝ) (w : I → ℝ)
    (hit : T → I → Prop) [∀ x i, Decidable (hit x i)]
    (cover : ∀ x ∈ A, 1 ≤ ∑ i, if hit x i then w i else 0) :
    (∑ x ∈ A, clip (t * X x)) ≤
      ∑ i, w i * ∑ x ∈ A.filter (fun x => hit x i), clip (t * X x) := by
  calc
    _ ≤ ∑ x ∈ A, (∑ i, if hit x i then w i else 0) * clip (t * X x) := by
      refine sum_le_sum fun x hx => ?_
      exact le_mul_of_one_le_left (nonneg _) (cover x hx)
    _ = _ := by
      simp only [sum_mul, ite_mul, zero_mul, sum_filter, mul_sum, mul_ite, mul_zero]
      exact sum_comm

/-- Unit fractional coverage, uniqueness within each family, and
a one-sided test for pairs sharing a witness imply the finite bound. -/
theorem bound (A B : Finset T) (X Y : T → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hit : T → I → Prop) [∀ x i, Decidable (hit x i)]
    (ca : ∀ x ∈ A, 1 ≤ ∑ i, if hit x i then w i else 0)
    (cb : ∀ y ∈ B, 1 ≤ ∑ i, if hit y i then w i else 0)
    (ua : ∀ i, ∀ x ∈ A, ∀ y ∈ A, hit x i → hit y i → x = y)
    (ub : ∀ i, ∀ x ∈ B, ∀ y ∈ B, hit x i → hit y i → x = y)
    (cross : ∀ i, ∀ x ∈ A, ∀ y ∈ B, hit x i → hit y i → X x + Y y ≤ 0) :
    (A.card : ℝ) + B.card + t * ((∑ x ∈ A, X x) + ∑ y ∈ B, Y y) -
      t^4 * ((∑ x ∈ A, X x ^ 4) + ∑ y ∈ B, Y y ^ 4) ≤ 2 * ∑ i, w i := by
  have cost := add_le_add ((sum_lower A X t).trans (pay A X t w hit ca))
    ((sum_lower B Y t).trans (pay B Y t w hit cb))
  rw [← sum_add_distrib] at cost
  refine le_trans (le_of_eq (by ring)) (cost.trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add, mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  apply joint_cap _ _ X Y ht
  · exact fun x hx y hy => ua i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · exact fun x hx y hy => ub i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · exact fun x hx y hy => cross i x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2

section Layers
variable {P Q : Type*} [PartialOrder P] [LinearOrder Q] {r : ℕ}
variable {C : I → Finset P} {w : I → ℝ}

/-- On a common chain comparable states of equal rank are identical. -/
theorem equal_on_chain {rk : P → Q} (hr : StrictMono rk) {x y : P}
    (cmp : x ≤ y ∨ y ≤ x) (same : rk x = rk y) : x = y := by
  by_contra ne
  rcases cmp with h | h
  · exact (hr (lt_of_le_of_ne h ne)).ne same
  · exact (hr (lt_of_le_of_ne h (Ne.symm ne))).ne same.symm

theorem unique_layer (hf : Fractional.Covers r C w)
    {rk : P → Q} (hr : StrictMono rk) (u : Fin r → Q)
    (A : Finset (Fin r → P)) (ha : ∀ x ∈ A, StrictMono x ∧ ∀ l, rk (x l) = u l)
    (i : I) (x : Fin r → P) (hx : x ∈ A) (y : Fin r → P) (hy : y ∈ A)
    (hitx : ∀ l, x l ∈ C i) (hity : ∀ l, y l ∈ C i) : x = y := by
  funext l
  exact equal_on_chain hr (hf.1 i _ (hitx l) _ (hity l))
    (((ha x hx).2 l).trans ((ha y hy).2 l).symm)

/-- Actual rank layers of strict flags. The same chain must contain
all states of each flag. The upper layer uses the negative score. -/
theorem rank_layers (hf : Fractional.Covers r C w)
    {rk : P → Q} (hr : StrictMono rk)
    (j : Fin r) (u v : Fin r → Q) (step : u j < v j)
    (away : ∀ l, l ≠ j → u l = v l)
    (A B : Finset (Fin r → P))
    (ha : ∀ x ∈ A, StrictMono x ∧ ∀ l, rk (x l) = u l)
    (hb : ∀ y ∈ B, StrictMono y ∧ ∀ l, rk (y l) = v l)
    (H : (Fin r → P) → ℝ) (hm : Bins.MonoAt j H) {t : ℝ} (ht : 0 ≤ t) :
    (A.card : ℝ) + B.card + t * ((∑ x ∈ A, H x) - ∑ y ∈ B, H y) -
      t^4 * ((∑ x ∈ A, H x ^ 4) + ∑ y ∈ B, H y ^ 4) ≤ 2 * ∑ i, w i := by
  have cross (i : I) (x : Fin r → P) (hx : x ∈ A) (y : Fin r → P) (hy : y ∈ B)
      (hitx : ∀ l, x l ∈ C i) (hity : ∀ l, y l ∈ C i) : H x + -H y ≤ 0 := by
    rw [← sub_eq_add_neg, sub_nonpos]
    apply hm
    · intro l hl
      apply equal_on_chain hr (hf.1 i _ (hitx l) _ (hity l))
      rw [(ha x hx).2 l, (hb y hy).2 l, away l hl]
    · rcases hf.1 i _ (hitx j) _ (hity j) with le | le
      · exact le
      · have wrong := hr.monotone le
        rw [(ha x hx).2 j, (hb y hy).2 j] at wrong
        exact False.elim (step.not_ge wrong)
  have payBoth := bound A B H (fun y => -H y) ht w hf.2.1 (fun x i => ∀ l, x l ∈ C i)
    (fun x hx => hf.2.2 x (ha x hx).1) (fun y hy => hf.2.2 y (hb y hy).1)
    (unique_layer hf hr u A ha) (unique_layer hf hr v B hb) cross
  simpa only [sum_neg_distrib, sub_eq_add_neg, show ∀ z : ℝ, (-z)^4 = z^4 from
    fun z => by ring] using payBoth

/-- A one-letter monotone score remains monotone after summation,
centering, and nonnegative rescaling on product flags. -/
theorem product_score {n : ℕ} {j : Fin r} (h : (Fin r → P) → ℝ)
    (hh : Bins.MonoAt j h) (c z : ℝ) (hz : 0 ≤ z) :
    Bins.MonoAt (P := Fin n → P) j (fun x =>
      ((∑ i, h (fun l => x l i)) - c) * z) := by
  intro x y away le
  apply mul_le_mul_of_nonneg_right _ hz
  exact sub_le_sub (sum_le_sum fun i _ => hh _ _ (fun l hl => congrFun (away l hl) i) (le i)) le_rfl

end Layers

/-- The first-moment advantage dominates the size deficit and clipping
loss when t is sufficiently small. M and B are layer sizes, D the
oriented first-moment sum, Q the fourth-moment sum, W the cover cost. -/
theorem margin {M B W D Q t α C₀ C₁ : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (size : (1-C₀*t^4)*M ≤ B) (first : α/4*t^2*M ≤ D) (fourth : Q ≤ C₁*M)
    (small_t : (C₀+C₁)*t ≤ α/8)
    (dual : M+B+t*D-t^4*Q ≤ 2*W) :
    (1 + α*t^3/16)*M ≤ W := by
  have gain := mul_le_mul_of_nonneg_left first ht
  have loss := mul_le_mul_of_nonneg_left fourth (pow_nonneg ht 4)
  have tiny := mul_le_mul_of_nonneg_right small_t (mul_nonneg (pow_nonneg ht 3) hM)
  linarith only [size,gain,loss,tiny,dual]

#print axioms nonneg
#print axioms cap
#print axioms lower
#print axioms pair
#print axioms sum_lower
#print axioms small
#print axioms joint_cap
#print axioms pay
#print axioms bound
#print axioms equal_on_chain
#print axioms unique_layer
#print axioms rank_layers
#print axioms product_score
#print axioms margin
end
end TwoLayerGap
