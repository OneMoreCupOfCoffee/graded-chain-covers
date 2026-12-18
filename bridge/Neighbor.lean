import Context

/-!
When a binary outcome ignoring j can have nonzero projected slope at j,
one exact pair of adjacent observations already gives a negative slope.
There is no assumption on rank increments or the number of observations.

Write R for the observed rank, μ for its mean given all other entries,
e for the squared norm of the dual, and g = d + e(R−μ). The admissible
interval depends only on the neighbors. On each fiber g is constant,
and R−μ is centered. This gives the identity ∑ g² = −e ∑ d μ.
-/
namespace LocalFlags
open Finset
open scoped Classical

variable {P : Type} {r : ℕ} {j : Fin r}

def NeighborOnly (j : Fin r) (H : (Fin r → P) → Prop) : Prop :=
  ∀ x y, (∀ k : Fin r, (k.val + 1 = j.val ∨ j.val + 1 = k.val) → x k = y k) →
    (H x ↔ H y)

theorem NeighborOnly.off {H : (Fin r → P) → Prop} (h : NeighborOnly j H) :
    ConstantOff j H :=
  fun x y e => h x y (fun k hk => e k (by omega))

variable [PartialOrder P] [BoundedOrder P]

def neighborPair (j : Fin r) (x : Fin r → P) : P × P :=
  (if h : 0 < j.val then x ⟨j.val-1,by omega⟩ else ⊥,
   if h : j.val+1 < r then x ⟨j.val+1,h⟩ else ⊤)

theorem pair_only (p : P × P) :
    NeighborOnly j (fun x => neighborPair j x = p) := by
  intro x y h
  have e : neighborPair j x = neighborPair j y := by
    unfold neighborPair
    apply Prod.ext
    · dsimp only
      split
      · apply h
        simp only
        omega
      · rfl
    · dsimp only
      split
      · apply h
        exact Or.inr rfl
      · rfl
  exact ⟨fun z => e.symm.trans z,fun z => e.trans z⟩

variable [Fintype P] {ρ : P → ℝ} {d : W r P → ℝ}

noncomputable def intervalMean (ρ : P → ℝ) (p : P × P) : ℝ :=
  IntervalLaw.mean (fun t : Set.Icc p.1 p.2 => ρ t.val)

noncomputable def within (ρ : P → ℝ) (j : Fin r) (x : W r P) : ℝ :=
  ρ (x.val j) - intervalMean ρ (neighborPair j x.val)

theorem within_sum (ρ : P → ℝ) (j : Fin r) (x : W r P) :
    (∑ y : W r P with Same j x y, within ρ j y) = 0 := by
  let : Nonempty (Set.Icc (left j x) (right j x)) := ⟨⟨x.val j,bounds j x⟩⟩
  rw [fiber_sum]
  refine Eq.trans ?_ (IntervalLaw.center_sum
    (fun t : Set.Icc (left j x) (right j x) => ρ t.val))
  apply sum_congr rfl
  intro t _
  obtain ⟨hl,hu⟩ := same_bounds j x _ (place_same j x t)
  have e : neighborPair j (place j x t).val = (left j x,right j x) :=
    Prod.ext hl.symm hu.symm
  rw [within,e,place_at]
  rfl

theorem within_orthogonal (ρ : P → ℝ) (j : Fin r) (f : W r P → ℝ)
    (fixed : ∀ x y, Same j x y → f x = f y) :
    (∑ x, f x * within ρ j x) = 0 := by
  have hz (x : W r P) : (∑ y with Same j x y, f y * within ρ j y) = 0 := by
    calc
      _ = ∑ y with Same j x y, f x * within ρ j y := by
        refine sum_congr rfl (fun y hy => ?_)
        rw [fixed x y (mem_filter.mp hy).2]
      _ = 0 := by rw [← mul_sum, within_sum, mul_zero]
  refine le_antisymm (sum_fibers_nonpos j _ (fun x => (hz x).le)) ?_
  have neg := sum_fibers_nonpos j (fun y => -(f y * within ρ j y))
    (fun x => by rw [sum_neg_distrib,hz,neg_zero])
  rwa [sum_neg_distrib,neg_nonpos] at neg

noncomputable def fiberBias (ρ : P → ℝ) (j : Fin r) (d : W r P → ℝ) (x : W r P) : ℝ :=
  d x + (∑ z, d z ^ 2) * within ρ j x

theorem Dual.bias_same (hd : Dual ρ j d) (x y : W r P) (h : Same j x y) :
    fiberBias ρ j d x = fiberBias ρ j d y := by
  obtain ⟨hl,hu⟩ := same_bounds j x y h
  have e : neighborPair j x.val = neighborPair j y.val := Prod.ext hl hu
  unfold fiberBias within
  rw [e]
  linarith only [hd.change x y h]

theorem Dual.bias_energy (hd : Dual ρ j d) :
    (∑ x, fiberBias ρ j d x ^ 2) =
      -(∑ z, d z ^ 2) * (∑ x, d x * intervalMean ρ (neighborPair j x.val)) := by
  let e := ∑ z, d z ^ 2
  let g := fiberBias ρ j d
  let μ (x : W r P) := intervalMean ρ (neighborPair j x.val)
  have moment : (∑ x, d x * ρ (x.val j)) = -1 := by simpa using hd.2.2 j
  calc
    _ = (∑ x, d x * g x) + e * (∑ x, g x * within ρ j x) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      change g x ^ 2 = _
      have gx : g x = d x + e * within ρ j x := rfl
      rw [gx]
      ring
    _ = ∑ x, d x * g x := by
      rw [within_orthogonal ρ j g hd.bias_same,mul_zero,add_zero]
    _ = (∑ x, d x ^ 2) + e * ((∑ x, d x * ρ (x.val j)) - ∑ x, d x * μ x) := by
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      change d x * (d x + e * (ρ (x.val j) - μ x)) = _
      ring
    _ = _ := by
      rw [moment]
      unfold μ e
      ring

theorem Dual.mean_negative (hd : Dual ρ j d) (bad : ¬ Blind j d) :
    (∑ x, d x * intervalMean ρ (neighborPair j x.val)) < 0 := by
  have nz : ∃ x, fiberBias ρ j d x ≠ 0 := by
    by_contra! zero
    obtain ⟨H,fixed,pos⟩ := hd.witness bad
    let f (x : W r P) : ℝ := if H x.val then 1 else 0
    have same (x y : W r P) (h : Same j x y) : f x = f y :=
      if_congr (fixed x.val y.val h) rfl rfl
    have vanish : (∑ x, d x * f x) = 0 := by
      calc
        _ = -(∑ z, d z ^ 2) * (∑ x, f x * within ρ j x) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          have hx := zero x
          unfold fiberBias at hx
          rw [eq_neg_of_add_eq_zero_left hx]
          ring
        _ = 0 := by rw [within_orthogonal ρ j f same,mul_zero]
    exact pos.ne' vanish
  obtain ⟨x,hx⟩ := nz
  have pos : 0 < ∑ x, fiberBias ρ j d x ^ 2 :=
    sum_pos' (fun y _ => sq_nonneg _) ⟨x,mem_univ x,sq_pos_of_ne_zero hx⟩
  rw [hd.bias_energy] at pos
  by_contra! nn
  exact pos.not_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.energy.le) nn)

theorem Dual.pair_witness (hd : Dual ρ j d) (bad : ¬ Blind j d) :
    ∃ p : P × P, 0 < ∑ x : W r P with neighborPair j x.val = p, d x := by
  let z (x : W r P) := neighborPair j x.val
  by_contra! h
  have total : (∑ p, ∑ x with z x = p, d x) = 0 :=
    (sum_fiberwise univ z d).trans hd.2.1
  have zero := (sum_eq_zero_iff_of_nonpos (fun p _ => h p)).mp total
  apply (hd.mean_negative bad).ne
  rw [← sum_fiberwise univ z]
  apply sum_eq_zero
  intro p hp
  calc
    _ = ∑ x with z x = p, d x * intervalMean ρ p := by
      refine sum_congr rfl fun x hx => ?_
      change d x * intervalMean ρ (z x) = _
      rw [(mem_filter.mp hx).2]
    _ = 0 := by rw [← sum_mul,zero p hp,zero_mul]

theorem Dual.neighbor_witness (hd : Dual ρ j d) (bad : ¬ Blind j d) :
    ∃ H : (Fin r → P) → Prop, NeighborOnly j H ∧
      0 < ∑ x, d x * (if H x.val then 1 else 0) := by
  obtain ⟨p,hp⟩ := hd.pair_witness bad
  refine ⟨_,pair_only p,?_⟩
  rw [sum_filter] at hp
  apply lt_of_lt_of_eq hp
  refine sum_congr rfl fun x _ => ?_
  by_cases eq : neighborPair j x.val = p
  · rw [ite_eq_left eq,ite_eq_left eq,mul_one]
  · rw [ite_eq_right eq,ite_eq_right eq,mul_zero]

#print axioms Dual.mean_negative
#print axioms Dual.pair_witness
#print axioms Dual.neighbor_witness
#print axioms NeighborOnly.off
#print axioms pair_only
#print axioms within_sum
#print axioms within_orthogonal
#print axioms Dual.bias_same
#print axioms Dual.bias_energy
end LocalFlags
