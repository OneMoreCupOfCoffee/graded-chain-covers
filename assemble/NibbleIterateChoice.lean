import NibbleStep

/-! Explicit contraction and a finite iteration count depending on the
size bound and desired slack alone. -/
noncomputable section
namespace Dasef.Nibble
open Filter Real
open scoped Topology

theorem iteration_parameters (s : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (τ ρ a : ℝ) (m : ℕ), 0 < τ ∧ exp (-τ) < ρ ∧ 0 < a ∧
      τ + a * ρ = a ∧ a + ρ ^ m * (s : ℝ) ≤ 1 + δ := by
  let τ := δ / 4
  let a := 1 + 2 * τ
  let ρ := (1 + τ) / a
  have ht : 0 < τ := by unfold τ; positivity
  have hp : 0 < 1 + τ := by positivity
  have ha : 0 < a := by unfold a; positivity
  have hρ : 0 < ρ := div_pos hp ha
  have h₁ : ρ < 1 := (div_lt_one ha).mpr (by unfold a; linarith)
  have h₂ : exp (-τ) < ρ := by
    rw [exp_neg,← one_div]
    refine lt_of_le_of_lt (one_div_le_one_div_of_le hp ?_) ((div_lt_div_iff₀ hp ha).mpr ?_)
    · linarith [add_one_le_exp τ]
    · unfold a
      nlinarith [mul_pos ht ht]
  have he : τ + a * ρ = a := by
    unfold ρ
    rw [mul_div_cancel₀ _ ha.ne']
    unfold a
    ring
  have hlim : Tendsto (fun m : ℕ => ρ ^ m * (s : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le h₁).mul_const (s : ℝ)
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))).exists
  refine ⟨τ,ρ,a,m,ht,h₂,ha,he,?_⟩
  change ρ ^ m * (s : ℝ) < δ / 2 at hm
  unfold a τ
  linarith

#print axioms iteration_parameters
end Dasef.Nibble
