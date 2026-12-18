import Rigid
import FiberFlow

/-!
Identify the only possible rank-affine law. A probability on moves
gives zero net displacement within every context. On the shortest
intervals this pins the affine function, and rigidity extends the
formula to all flags.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}
variable {j : Fin r} {ρ : P → ℝ} {d : W r P → ℝ}

theorem Law.pair (law : Law j d) (g : W r P → ℝ) (c : ℝ)
    (gap : ∀ x y, Moves j x y → g x - g y = c) :
    (∑ x, d x * g x) = c := by
  obtain ⟨p,_,total,eq⟩ := law
  simp only [eq,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ e : Step P j, p e * c := by
      apply sum_congr rfl
      intro e _
      simp only [mul_assoc,← mul_sum]
      congr 1
      simpa [Flux.edge,sub_mul,sum_sub_distrib] using gap _ _ e.property
    _ = _ := by rw [← sum_mul,total,one_mul]

theorem Law.moments (law : Law j d)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) :
    (∑ x, d x) = 0 ∧ ∀ k, (∑ x, d x * ρ (x.val k)) = if j = k then -1 else 0 := by
  constructor
  · simpa using law.pair (fun _ => 1) 0 (by intros; ring)
  · intro k
    apply law.pair (fun x => ρ (x.val k))
    intro x y h
    by_cases e : j = k
    · subst k
      rw [ite_eq_left rfl]
      linarith only [step _ _ h.2]
    · rw [ite_eq_right e,h.1 k (Ne.symm e),sub_self]

theorem Law.zero_fiber (law : Law j d) (x : W r P) :
    (∑ y : W r P with Same j x y, d y) = 0 := by
  have h := law.pair (fun y => if Same j x y then 1 else 0) 0 (by
    intro u v e
    have same : Same j x u ↔ Same j x v :=
      ⟨fun hu k hk => (hu k hk).trans (e.1 k hk),
       fun hv k hk => (hv k hk).trans (e.1 k hk).symm⟩
    simp [same])
  simpa [mul_ite,← sum_filter] using h

theorem Law.positive_energy (law : Law j d)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) :
    0 < ∑ x, d x ^ 2 := by
  have h := (law.moments step).2 j
  have ne : ∃ x, d x ≠ 0 := by
    by_contra! all
    simp [all] at h
  obtain ⟨x,hx⟩ := ne
  exact sum_pos' (fun y _ => sq_nonneg (d y)) ⟨x,mem_univ x,sq_pos_of_ne_zero hx⟩

theorem Law.change (law : Law j d)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (aff : Affine ρ d)
    (x y : W r P) (h : Same j x y) :
    d y - d x = -(∑ z, d z ^ 2) * (ρ (y.val j) - ρ (x.val j)) := by
  obtain ⟨a,b,eq⟩ := aff
  have val : (∑ z, d z ^ 2) = -b j := by
    simp only [sq]
    apply law.pair d
    intro u v e
    have c := change_one a b eq j u v e.1
    rw [step _ _ e.2] at c
    linarith only [c]
  rw [val,neg_neg]
  exact change_one a b eq _ x y h

variable [BoundedOrder P]

theorem short_total (j : Fin r) (x : W r P) (h : Short j x) (ρ : P → ℝ) :
    (∑ y : W r P with Same j x y, D ρ j y) = 0 := by
  rw [fiber_sum]
  simp only [place_D]
  have le := (bounds j x).1.trans (bounds j x).2
  let a : Set.Icc (left j x) (right j x) := ⟨left j x, le_rfl,le⟩
  let b : Set.Icc (left j x) (right j x) := ⟨right j x,le,le_rfl⟩
  rcases h with eq | cov
  · apply sum_eq_zero
    intro t _
    have e : t.val = right j x := le_antisymm t.property.2 (eq.ge.trans t.property.1)
    rw [e,eq]
    ring
  · have ab : a ≠ b := fun e => cov.lt.ne (congrArg Subtype.val e)
    have small : (univ : Finset (Set.Icc (left j x) (right j x))) = {a,b} := by
      ext t
      simp only [mem_univ,mem_insert,mem_singleton,true_iff]
      by_cases e : t = a
      · exact Or.inl e
      right
      by_contra f
      exact cov.2 (lt_of_le_of_ne t.property.1 (fun q => e (Subtype.ext q.symm)))
        (lt_of_le_of_ne t.property.2 (fun q => f (Subtype.ext q)))
    rw [small,sum_pair ab]
    dsimp only [a,b]
    ring

theorem Law.formula [Nontrivial P] (law : Law j d) (hr : 2 ≤ r)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (aff : Affine ρ d) :
    d = fun x => ((∑ z, d z ^ 2)/2) * D ρ j x := by
  let c := (∑ z, d z ^ 2)/2
  let f (x : W r P) := d x + (-c)*D ρ j x
  have af : Affine ρ f := aff.add ((affine_D ρ j).scale (-c))
  have vanish (x : W r P) (hs : Short j x) : f x = 0 := by
    let S := univ.filter (fun y => Same j x y)
    have same (y : W r P) (hy : y ∈ S) : f y = f x := by
      have h := (mem_filter.mp hy).2
      obtain ⟨l,u⟩ := same_bounds j x y h
      have e := law.change step aff x y h
      unfold f D c
      rw [l,u]
      linarith only [e]
    have z : (∑ y ∈ S, f y) = 0 := by
      unfold f S
      rw [sum_add_distrib,← mul_sum,law.zero_fiber,short_total j x hs ρ]
      ring
    rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at z
    have pos : 0 < S.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
    exact (mul_eq_zero.mp z).resolve_left (by positivity)
  funext x
  have eq := rigid hr j step af vanish x
  unfold f c at eq
  linarith only [eq]

#print axioms Law.pair
#print axioms Law.moments
#print axioms Law.zero_fiber
#print axioms Law.positive_energy
#print axioms Law.change
#print axioms short_total
#print axioms Law.formula
end LocalFlags
