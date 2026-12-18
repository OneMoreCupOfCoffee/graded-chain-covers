import NibbleDrawLaw
import NibbleDrawRaw

/-! For an edge of weight w, omission has probability exp (-τw).
All survival tests share the same draw. Regularity is unnecessary. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E]

theorem draw (B : E → Finset V) (S : Finset V) (w : E → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ) (hw : ∀ i, 0 ≤ w i) :
    ∃ μ : Finset E → ℝ, (∀ X, 0 ≤ μ X) ∧ (∑ X, μ X = 1) ∧
      avg μ (fun X => (X.card : ℝ)) ≤ τ * ∑ i, w i ∧
      ∀ A : Finset V, A ⊆ S →
        avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A) := by
  let q (i : E) := exp (-τ * w i)
  have hq (i : E) : 0 ≤ q i ∧ q i ≤ 1 :=
    ⟨exp_nonneg _,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ) (hw i))⟩
  obtain ⟨μ,hμ,hs,hc,ht⟩ := bernoulli q hq
  refine ⟨μ,hμ,hs,?_,?_⟩
  · rw [hc,mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold q
    linarith [add_one_le_exp (-τ * w i)]
  intro A hA
  suffices h : ∀ P : E → Prop, (∀ i, P i ↔ Disjoint (B i) A) →
      avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A) from
    h (fun i => Disjoint (B i) A) (fun _ => Iff.rfl)
  intro P hp
  have he (X : Finset E) : A ⊆ left B S X ↔ ∀ i ∈ X, P i := by
    rw [left,subset_sdiff,and_iff_right hA,disjoint_comm,disjoint_biUnion_left]
    simp_rw [hp]
  calc
    _ = avg μ (fun X => if ∀ i ∈ X, P i then 1 else 0) := by
      refine sum_congr rfl fun X _ => ?_
      by_cases h : A ⊆ left B S X
      · simp only [ite_eq_left h,ite_eq_left ((he X).mp h)]
      · simp only [ite_eq_right h,ite_eq_right (mt (he X).mpr h)]
    _ = ∏ i, if P i then 1 else q i := ht P
    _ = exp (-τ * load B w A) := by
      rw [load,mul_sum,exp_sum]
      refine prod_congr rfl fun i _ => ?_
      by_cases h : Disjoint (B i) A
      · simp [h,(hp i).mpr h]
      · simp [h,mt (hp i).mp h,q]

#print axioms draw
end Dasef.Nibble
