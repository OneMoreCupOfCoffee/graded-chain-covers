import NibbleBase

/-! A Bernoulli law on finite subsets. The parameter q is the
probability of omitting an edge. The test P specifies allowed edges. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E : Type} [Fintype E]

theorem bernoulli (q : E → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ μ : Finset E → ℝ, (∀ X, 0 ≤ μ X) ∧ (∑ X, μ X = 1) ∧
      avg μ (fun X => (X.card : ℝ)) = ∑ i, (1 - q i) ∧
      ∀ P : E → Prop, avg μ (fun X => if ∀ i ∈ X, P i then 1 else 0) =
        ∏ i, if P i then 1 else q i := by
  let f (i : E) := 1 - q i
  let μ (X : Finset E) := (∏ i ∈ X, f i) * ∏ i ∈ univ \ X, q i
  have test (P : E → Prop) : avg μ (fun X => if ∀ i ∈ X, P i then 1 else 0) =
      ∏ i, if P i then 1 else q i := by
    let g (i : E) := if P i then f i else 0
    have he (i : E) : (if P i then 1 else q i) = g i + q i := by
      by_cases h : P i <;> simp [g,f,h]
    rw [prod_congr rfl (fun i _ => he i),prod_add,powerset_univ]
    refine sum_congr rfl fun X _ => ?_
    by_cases h : ∀ i ∈ X, P i
    · simp only [ite_eq_left h,mul_one]
      exact congrArg (fun a => a * ∏ i ∈ univ \ X, q i)
        (prod_congr rfl fun i hi => (ite_eq_left (h i hi)).symm : (∏ i ∈ X, f i) = ∏ i ∈ X, g i)
    · simp only [ite_eq_right h,mul_zero]
      obtain ⟨i,hi⟩ := not_forall.mp h
      obtain ⟨hX,hP⟩ := not_imp.mp hi
      rw [prod_eq_zero hX (show g i = 0 from ite_eq_right hP),zero_mul]
  have hs : ∑ X, μ X = 1 := by simpa [avg] using test (fun _ => True)
  have single (i : E) (P : E → Prop) (hp : ∀ j, P j ↔ j ≠ i) :
      avg μ (fun X => if i ∈ X then 1 else 0) = 1 - q i := by
    have hn : avg μ (fun X => if ∀ j ∈ X, P j then 1 else 0) = q i := by
      rw [test P,prod_eq_single i]
      · simp [hp]
      · intro j _ h
        exact ite_eq_left ((hp j).mpr h)
      · simp
    calc
      _ = (∑ X, μ X) - avg μ (fun X => if ∀ j ∈ X, P j then 1 else 0) := by
        unfold avg
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun X _ => ?_
        have he : (∀ j ∈ X, P j) ↔ i ∉ X :=
          ⟨fun h hi => (hp i).mp (h i hi) rfl,fun hi j hj => (hp j).mpr fun e => hi (e ▸ hj)⟩
        by_cases h : i ∈ X
        · simp only [ite_eq_left h,ite_eq_right (mt he.mp (not_not.mpr h)),mul_one,mul_zero,
            sub_zero]
        · simp only [ite_eq_right h,ite_eq_left (he.mpr h),mul_zero,mul_one,sub_self]
      _ = 1 - q i := by rw [hs,hn]
  refine ⟨μ,fun X => mul_nonneg (prod_nonneg (fun i _ => sub_nonneg.mpr (hq i).2))
    (prod_nonneg (fun i _ => (hq i).1)),hs,?_,test⟩
  have ha (X : Finset E) : (X.card : ℝ) = ∑ i, if i ∈ X then 1 else 0 := by
    rw [sum_boole]
    simp
  unfold avg
  simp_rw [ha,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => single i (fun j => j ≠ i) (fun _ => Iff.rfl)

#print axioms bernoulli
end Dasef.Nibble
