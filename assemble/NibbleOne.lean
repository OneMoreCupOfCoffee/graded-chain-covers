import NibbleStep
import NibbleRepair
import NibbleDraw
import NibbleVariance

/-! A single finite draw trades off the number of selected edges
and the weight of an exact fractional cover of the residual vertices. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical

theorem one_step : Step := by
  intro s τ ρ hτ hρ
  obtain ⟨η,he,κ₀,hκ₀,ht⟩ := threshold s τ ρ hρ
  refine ⟨κ₀,hκ₀,?_⟩
  intro E V iE iV B S w κ C hk hu hC hsize hsing h
  have hc : scatter s τ (upper s τ κ) κ ≤ η^2 ∧
      upper s τ κ + (s+1)*(s*η) ≤ ρ := ht κ hk hu
  obtain ⟨μ,hn,hnorm,hcnt,hsurv⟩ := draw B S w τ hτ.le h.nonneg
  let a := fun X => raw B w τ (left B S X)
  let price := fun X => (∑ i, a X i) + ((s:ℝ)+1) * ∑ v, |error B (left B S X) (a X) v|
  have hw : 0 ≤ ∑ i, w i := sum_nonneg fun i _ => h.nonneg i
  have hp : avg μ price ≤ ρ * ∑ i, w i := by
    unfold price
    rw [avg_add,avg_scale]
    refine le_trans (add_le_add (total_raw B S w h hk hsize hτ.le μ hsurv)
      (mul_le_mul_of_nonneg_left (total_error B S w h hk hsize hτ.le μ hsurv hn hnorm he hc.1)
        (by positivity))) ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right hc.2 hw
  have hf : avg μ (fun X => (X.card:ℝ) + C * price X) ≤ (τ + C * ρ) * ∑ i, w i := by
    rw [avg_add,avg_scale,add_mul,mul_assoc]
    exact add_le_add hcnt (mul_le_mul_of_nonneg_left hp hC)
  obtain ⟨X,hX⟩ := some_low μ hn hnorm _ hf
  obtain ⟨b,hb,hbill⟩ := repair B (left B S X) (a X)
    (raw_nonneg B w τ _ h.nonneg) hsize hsing (raw_inside B w τ _)
    (raw_pair B S w τ _ h hsize hτ.le)
  exact ⟨X,b,hb,(add_le_add le_rfl (mul_le_mul_of_nonneg_left hbill hC)).trans hX⟩

#print axioms one_step
end Dasef.Nibble
