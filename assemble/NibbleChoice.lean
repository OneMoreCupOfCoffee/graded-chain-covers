import NibbleBase

/-! Fixed-rank tolerances: first choose an error in degree, then
a uniform pair threshold small enough for the second moment. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real Filter Topology

def scatter (s : ℕ) (τ u κ : ℝ) :=
  u + u * exp (τ*s) * (s*κ) - exp (-τ)

theorem threshold (s : ℕ) (τ ρ : ℝ) (hρ : exp (-τ) < ρ) :
    ∃ η : ℝ, 0 < η ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      let u := exp (-τ + τ * (2 * (s:ℝ))^2 * κ)
      scatter s τ u κ ≤ η^2 ∧ u + (s+1) * (s*η) ≤ ρ := by
  let c := ((s:ℝ)+1) * s
  let η := (ρ - exp (-τ)) / (c+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have he : 0 < η := div_pos (sub_pos.mpr hρ) (by positivity)
  have hm : exp (-τ) + (s+1) * (s*η) < ρ := by
    have eq : η * (c+1) = ρ - exp (-τ) := div_mul_cancel₀ _ (by positivity)
    unfold c at eq
    nlinarith
  let f := fun κ : ℝ => exp (-τ + τ * (2 * (s:ℝ))^2 * κ)
  have h1 : Continuous (fun κ => scatter s τ (f κ) κ) := by
    unfold scatter f
    fun_prop
  have h2 : Continuous (fun κ => f κ + (s+1) * (s*η)) := by
    unfold f
    fun_prop
  have a : ∀ᶠ κ in 𝓝 (0:ℝ), scatter s τ (f κ) κ < η^2 :=
    h1.continuousAt.eventually (gt_mem_nhds (by simpa [scatter,f] using pow_pos he 2))
  have b : ∀ᶠ κ in 𝓝 (0:ℝ), f κ + (s+1) * (s*η) < ρ :=
    h2.continuousAt.eventually (gt_mem_nhds (by simpa [f] using hm))
  obtain ⟨d,hd,h⟩ := Metric.eventually_nhds_iff.mp (a.and b)
  refine ⟨η,he,d/2,by positivity,?_⟩
  intro κ hk hu
  have hlt : dist κ 0 < d := by rw [Real.dist_eq,sub_zero,abs_of_nonneg hk]; linarith
  exact ⟨(h hlt).1.le,(h hlt).2.le⟩

theorem some_low {A : Type} [Fintype A] (μ : A → ℝ) (hn : ∀ a, 0 ≤ μ a)
    (ht : ∑ a, μ a = 1) (f : A → ℝ) {b : ℝ} (h : avg μ f ≤ b) :
    ∃ a, f a ≤ b := by
  by_contra! ha
  have hp : ∃ a, 0 < μ a := by
    by_contra! hh
    have hz := sum_nonpos (s := univ) (f := μ) (fun i _ => hh i)
    linarith
  obtain ⟨a,hpos⟩ := hp
  have lt : avg μ (fun _ => b) < avg μ f :=
    sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (ha i).le (hn i))
      ⟨a,mem_univ _,mul_lt_mul_of_pos_left (ha a) hpos⟩
  rw [avg_const μ ht] at lt
  exact lt.not_ge h

#print axioms threshold
#print axioms some_low
end Dasef.Nibble
