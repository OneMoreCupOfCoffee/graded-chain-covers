import IntegralDual

/-! A minimal positive support cannot carry a second real solution of
the same linear equations, even if that solution has negative entries. -/
namespace Tickets
open Finset
open scoped Classical
noncomputable section
variable {E : Type} [Fintype E]

def supp (p : E → ℝ) : Finset E := univ.filter fun e => 0 < p e

theorem reduce_support (p q : E → ℝ) (nn : ∀ e, 0 ≤ p e)
    (same : ∑ e, p e = ∑ e, q e)
    (shrink : ∀ e, p e = 0 → q e = 0) (different : p ≠ q) :
    ∃ t : ℝ, (∀ e, 0 ≤ p e + t*(q e-p e)) ∧
      supp (fun e => p e+t*(q e-p e)) ⊂ supp p := by
  let s := univ.filter fun e => q e < p e
  have ns : s.Nonempty := by
    by_contra no
    have le : ∀ e ∈ univ, p e ≤ q e := by
      intro e he
      exact not_lt.mp (fun h => no ⟨e,mem_filter.mpr ⟨he,h⟩⟩)
    exact different (funext fun e =>
      (sum_eq_sum_iff_of_le le).mp same e (mem_univ e))
  obtain ⟨i,hi,small⟩ := exists_min_image s (fun e => p e / (p e - q e)) ns
  have d : 0 < p i - q i := sub_pos.mpr (mem_filter.mp hi).2
  let t := p i / (p i - q i)
  have ht : 0 ≤ t := div_nonneg (nn i) d.le
  have z : p i + t*(q i-p i) = 0 := by
    have h : t * (p i - q i) = p i := div_mul_cancel₀ _ d.ne'
    linarith only [h]
  refine ⟨t,?_,?_,?_⟩
  · intro e
    by_cases h : q e < p e
    · have le : t * (p e - q e) ≤ p e :=
        (le_div_iff₀ (sub_pos.mpr h)).mp (small e (mem_filter.mpr ⟨mem_univ e,h⟩))
      linarith only [le]
    exact add_nonneg (nn e) (mul_nonneg ht (sub_nonneg.mpr (le_of_not_gt h)))
  · intro e he
    refine mem_filter.mpr ⟨mem_univ e,lt_of_le_of_ne (nn e) ?_⟩
    intro h
    have pos := (mem_filter.mp he).2
    simp [shrink e h.symm,← h] at pos
  · intro bad
    have pos : 0 < p i := by
      refine lt_of_le_of_ne (nn i) fun h => ?_
      simp [shrink i h.symm,← h] at d
    have h : 0 < p i + t*(q i-p i) :=
      (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ i,pos⟩))).2
    exact h.ne' z

theorem sparse_unique (A : (E → ℝ) → Prop)
    (linear : ∀ p q, A p → A q → ∀ t : ℝ, A (fun e => p e+t*(q e-p e)))
    (one : ∀ p, A p → ∑ e, p e = 1)
    (valid : ∃ p, (∀ e, 0 ≤ p e) ∧ A p) :
    ∃ p, (∀ e, 0 ≤ p e) ∧ A p ∧ ∀ q, A q → (∀ e, p e = 0 → q e = 0) → p = q := by
  let good (k : ℕ) := ∃ p, (∀ e, 0 ≤ p e) ∧ A p ∧ (supp p).card = k
  have ex : ∃ k, good k := by
    obtain ⟨p,hp,ok⟩ := valid
    exact ⟨_,p,hp,ok,rfl⟩
  obtain ⟨p,hp,ok,eq⟩ := Nat.find_spec ex
  refine ⟨p,hp,ok,?_⟩
  intro q hq nz
  by_contra ne
  obtain ⟨t,nn,sub⟩ := reduce_support p q hp ((one p ok).trans (one q hq).symm) nz ne
  have lt := card_lt_card sub
  rw [eq] at lt
  exact Nat.find_min ex lt ⟨_,nn,linear p q ok hq t,rfl⟩

#print axioms reduce_support
#print axioms sparse_unique
end
end Tickets
