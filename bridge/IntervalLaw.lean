import Alternative

/-!
A finite interval with ranks rising by one on each upward edge.
Edge weights move down from hi to lo. We allow a singleton and put
no connectedness or rank symmetry assumptions on the graph.
-/
namespace IntervalLaw
open Finset
universe u v
variable {V : Type u} {E : Type v} [Fintype V]

noncomputable def mean (g : V → ℝ) : ℝ := (∑ x, g x) / (Fintype.card V : ℝ)

noncomputable def center (g : V → ℝ) (x : V) : ℝ := g x - mean g

/-- Population variance under uniform sampling of vertices. -/
noncomputable def variance (g : V → ℝ) : ℝ :=
  (∑ x, center g x ^ 2) / (Fintype.card V : ℝ)

def Optimal (lo hi : E → V) (ρ : V → ℝ) : Prop :=
  ∀ g : V → ℝ, (∀ e, 1 ≤ g (hi e) - g (lo e)) → variance ρ ≤ variance g

variable [Nonempty V]

theorem card_pos (V : Type u) [Fintype V] [Nonempty V] : 0 < (Fintype.card V : ℝ) := by
  exact_mod_cast Fintype.card_pos

theorem center_sum (g : V → ℝ) : (∑ x, center g x) = 0 := by
  simp only [center, mean, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ (card_pos V).ne', sub_self]

theorem center_lower (g : V → ℝ) : (∑ x, center g x ^ 2) ≤ ∑ x, g x ^ 2 := by
  calc
    _ ≤ (∑ x, center g x ^ 2) + (∑ _ : V, mean g ^ 2) :=
      le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    _ = (∑ x, center g x ^ 2) + (∑ _ : V, mean g ^ 2) +
        2 * mean g * (∑ x, center g x) := by rw [center_sum, mul_zero, add_zero]
    _ = _ := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by unfold center; ring

/-- The centered rank minimizes the raw squared norm among all
unit-gap competitors exactly when rank minimizes population variance. -/
theorem optimal_iff_raw (lo hi : E → V) (ρ : V → ℝ) :
    Optimal lo hi ρ ↔ ∀ g : V → ℝ, (∀ e, 1 ≤ g (hi e) - g (lo e)) →
      (∑ x, center ρ x ^ 2) ≤ ∑ x, g x ^ 2 := by
  constructor
  · intro opt g gap
    have h := opt g gap
    unfold variance at h
    exact le_trans ((div_le_div_iff_of_pos_right (card_pos V)).mp h) (center_lower g)
  · intro raw g gap
    unfold variance
    apply (div_le_div_iff_of_pos_right (card_pos V)).mpr
    apply raw (center g)
    intro e
    simp only [center, sub_sub_sub_cancel_right]
    exact gap e

/-- First variation in a monotone direction characterizes the optimum.
With a positive pairing the descent lemma gives a strictly better score. -/
theorem optimal_iff_test (lo hi : E → V) (ρ : V → ℝ)
    (step : ∀ e, ρ (hi e) - ρ (lo e) = 1) :
    Optimal lo hi ρ ↔ ∀ h : V → ℝ, (∀ e, h (lo e) ≤ h (hi e)) →
      (∑ x, h x * (-center ρ x)) ≤ 0 := by
  have inc (e : E) : center ρ (hi e) - center ρ (lo e) = 1 := by
    rw [center, center, sub_sub_sub_cancel_right, step]
  rw [optimal_iff_raw]
  constructor
  · intro raw h mono
    by_contra! pos
    obtain ⟨t,ht,lt⟩ := Flux.descent (fun x => -center ρ x) h pos
    simp only [neg_neg] at lt
    apply lt.not_ge
    apply raw (fun x => center ρ x + t * h x)
    intro e
    linarith only [inc e, mul_le_mul_of_nonneg_left (mono e) ht.le]
  · intro test g gap
    let h := fun x => g x - center ρ x
    have mono (e : E) : h (lo e) ≤ h (hi e) := by
      unfold h
      linarith only [inc e, gap e]
    calc
      _ ≤ (∑ x, center ρ x ^ 2) - 2 * (∑ x, h x * (-center ρ x)) +
          (∑ x, h x ^ 2) := by
        have nn : 0 ≤ ∑ x, h x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        linarith only [test h mono, nn]
      _ = _ := by
        rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by unfold h; ring

variable [Fintype E] [DecidableEq V]

def Flow (lo hi : E → V) (d : V → ℝ) : Prop :=
  ∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧ ∀ x, d x = ∑ e, p e * Flux.edge lo hi e x

omit [Nonempty V] in
theorem flow_sum (lo hi : E → V) (d : V → ℝ) (h : Flow lo hi d) :
    (∑ x, d x) = 0 := by
  obtain ⟨p,_,hp⟩ := h
  simp only [hp]
  rw [sum_comm]
  simp [← mul_sum, Flux.edge, sum_sub_distrib]

omit [Nonempty V] in
theorem flow_iff_test (lo hi : E → V) (z : V → ℝ)
    (step : ∀ e, z (hi e) - z (lo e) = 1) :
    Flow lo hi (fun x => -z x) ↔
    ∀ h : V → ℝ, (∀ e, h (lo e) ≤ h (hi e)) → (∑ x, h x * (-z x)) ≤ 0 := by
  constructor
  · rintro ⟨p,hp,hd⟩ h hh
    exact Flux.edge_nonpositive lo hi p hp _ h hd hh
  · intro test
    let s := ∑ x, z x ^ 2
    have nn : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
    rcases nn.eq_or_lt with eq | pos
    · refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      intro x
      have bound : z x ^ 2 ≤ s :=
        single_le_sum (f := fun y => z y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)
      have zero : z x = 0 := by nlinarith only [bound,eq]
      simp [zero]
    · let d := fun x => (-z x) / s
      have moment : (∑ x, d x * z x) = -1 := by
        calc
          _ = ∑ x, -(z x ^ 2) / s := sum_congr rfl fun x _ => by unfold d; ring
          _ = -1 := by
            simp only [div_eq_mul_inv, ← sum_mul, sum_neg_distrib]
            rw [neg_mul, mul_inv_cancel₀ pos.ne']
      have law : Flux.Law lo hi d := by
        apply (Flux.law_iff lo hi d z step moment).mpr
        intro h mono
        simp only [d, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (test h mono) (inv_nonneg.mpr pos.le)
      obtain ⟨p,hp,_,hd⟩ := law
      refine ⟨fun e => s * p e, fun e => mul_nonneg pos.le (hp e), ?_⟩
      intro x
      calc
        _ = s * d x := (mul_div_cancel₀ _ pos.ne').symm
        _ = _ := by rw [hd, mul_sum]; simp only [mul_assoc]

omit [Nonempty V] [Fintype V] in
theorem flow_double (lo hi : E → V) (d : V → ℝ) :
    Flow lo hi (fun x => 2 * d x) ↔ Flow lo hi d := by
  constructor
  · rintro ⟨p,hp,hd⟩
    refine ⟨fun e => p e / 2, fun e => div_nonneg (hp e) (by norm_num), ?_⟩
    intro x
    dsimp only at hd
    have h : 2 * d x = 2 * ∑ e, p e / 2 * Flux.edge lo hi e x := by
      rw [hd, mul_sum]
      exact sum_congr rfl fun e _ => by ring
    linarith only [h]
  · rintro ⟨p,hp,hd⟩
    refine ⟨fun e => 2 * p e, fun e => mul_nonneg (by norm_num) (hp e), ?_⟩
    intro x
    dsimp only
    rw [hd, mul_sum]
    simp only [mul_assoc]

/-- The centered rank is variance minimizing precisely when its
negative is the divergence of nonnegative edge weights. -/
theorem centered_flow (lo hi : E → V) (ρ : V → ℝ)
    (step : ∀ e, ρ (hi e) - ρ (lo e) = 1) :
    Flow lo hi (fun x => -center ρ x) ↔ Optimal lo hi ρ := by
  have inc (e : E) : center ρ (hi e) - center ρ (lo e) = 1 := by
    rw [center, center, sub_sub_sub_cancel_right, step]
  exact (flow_iff_test lo hi (center ρ) inc).trans (optimal_iff_test lo hi ρ step).symm

/-- Net inflow minus outflow at x is a+b−2ρ(x), where a and b
are the two endpoint ranks. Zero variance needs no division. -/
theorem flow_iff (lo hi : E → V) (ρ : V → ℝ) (a b : ℝ)
    (step : ∀ e, ρ (hi e) - ρ (lo e) = 1) :
    Flow lo hi (fun x => a + b - 2 * ρ x) ↔
      mean ρ = (a+b)/2 ∧ Optimal lo hi ρ := by
  have aux (hm : mean ρ = (a+b)/2) :
      Flow lo hi (fun x => a + b - 2 * ρ x) ↔ Optimal lo hi ρ := by
    have eq : (fun x => a + b - 2 * ρ x) = fun x => 2 * (-center ρ x) := by
      funext x
      rw [center, hm]
      ring
    rw [eq, flow_double lo hi (fun x => -center ρ x), centered_flow lo hi ρ step]
  constructor
  · intro h
    have total := flow_sum lo hi _ h
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at total
    have hm : mean ρ = (a+b)/2 := by
      apply (div_eq_iff (card_pos V).ne').mpr
      linarith only [total]
    exact ⟨hm, (aux hm).mp h⟩
  · rintro ⟨hm, opt⟩
    exact (aux hm).mpr opt

/-- Direct statement for endpoints bot and top of the supplied interval.
The supplied edge list specifies the gap constraints on both sides. -/
theorem interval_iff (lo hi : E → V) (ρ : V → ℝ) (bot top : V)
    (step : ∀ e, ρ (hi e) - ρ (lo e) = 1) :
    (∃ p : E → ℝ, (∀ e, 0 ≤ p e) ∧ ∀ x, ρ bot + ρ top - 2 * ρ x =
      ∑ e, p e * ((if lo e = x then 1 else 0) - (if hi e = x then 1 else 0))) ↔
    mean ρ = (ρ bot + ρ top)/2 ∧
    ∀ g : V → ℝ, (∀ e, 1 ≤ g (hi e) - g (lo e)) → variance ρ ≤ variance g :=
  flow_iff lo hi ρ (ρ bot) (ρ top) step

#print axioms card_pos
#print axioms flow_double
#print axioms centered_flow
#print axioms flow_iff
#print axioms interval_iff
#print axioms center_sum
#print axioms center_lower
#print axioms optimal_iff_raw
#print axioms optimal_iff_test
#print axioms flow_sum
#print axioms flow_iff_test
end IntervalLaw
