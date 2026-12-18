import Criterion

/-!
A score on weak flags splits into a rank-affine predictor and a
residual orthogonal to the constant and every coordinate rank.
The dual uses sums, so the projected slope is a negative sum as well.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] {r : ℕ}

theorem affine_sum (ρ : P → ℝ) (f : Fin r → W r P → ℝ) (hf : ∀ i, Affine ρ (f i))
    (s : Finset (Fin r)) : Affine ρ (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Affine.constant 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

variable [Fintype P]

theorem affine_pair (ρ : P → ℝ) (c : ℝ) (β : Fin r → ℝ) (f : W r P → ℝ) :
    (∑ x, (c + ∑ k, β k * ρ (x.val k)) * f x) =
    c * (∑ x, f x) + ∑ k, β k * (∑ x, f x * ρ (x.val k)) := by
  simp only [add_mul,sum_add_distrib,sum_mul,mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl (fun k _ => sum_congr rfl (fun x _ => ?_))
  ring

theorem slope (ρ : P → ℝ) (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d)
    (h : W r P → ℝ) (c : ℝ) (β : Fin r → ℝ) (b : W r P → ℝ)
    (split : ∀ x, h x = c + (∑ k, β k * ρ (x.val k)) + b x)
    (zero : (∑ x, b x) = 0) (orth : ∀ k, (∑ x, b x * ρ (x.val k)) = 0) :
    β j = -(∑ x, h x * d x) := by
  have db : (∑ x, b x * d x) = 0 := by
    obtain ⟨a,u,e⟩ := hd.1
    simp only [mul_comm (b _) (d _)]
    simp only [e]
    rw [affine_pair]
    simp [zero,orth]
  have proj : (∑ x, (c + ∑ k, β k * ρ (x.val k)) * d x) = -β j := by
    rw [affine_pair]
    simp [hd.2.1,hd.2.2,mul_ite]
  have sum : (∑ x, h x * d x) = (∑ x, (c + ∑ k, β k * ρ (x.val k)) * d x) +
      (∑ x, b x * d x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [split,add_mul]
  rw [sum,proj,db,add_zero,neg_neg]

variable [BoundedOrder P] [Nontrivial P]

theorem regress (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (h : W r P → ℝ) :
    ∃ (c : ℝ) (β : Fin r → ℝ) (b : W r P → ℝ),
      (∀ x, h x = c + (∑ k, β k * ρ (x.val k)) + b x) ∧
      (∑ x, b x) = 0 ∧ (∀ k, (∑ x, b x * ρ (x.val k)) = 0) ∧
      β j = -(∑ x, h x * d x) := by
  let : Nonempty (W r P) := ⟨⟨fun _ => ⊥,monotone_const⟩⟩
  choose e he using fun k : Fin r => (dual_unique ρ step k).exists
  let m := fun k : Fin r => ∑ x, IntervalLaw.center h x * ρ (x.val k)
  let g := fun x => ∑ k, m k * e k x
  have ga : Affine ρ g := affine_sum ρ (fun k x => m k * e k x)
    (fun k => (he k).1.scale (m k)) univ
  let b := fun x => IntervalLaw.center h x + g x
  have zero : (∑ x, b x) = 0 := by
    have total (k) := (he k).2.1
    unfold b g
    rw [sum_add_distrib,IntervalLaw.center_sum,sum_comm]
    simp [← mul_sum,total]
  have orth (k) : (∑ x, b x * ρ (x.val k)) = 0 := by
    have moments (i) := (he i).2.2 k
    unfold b g
    simp only [add_mul,sum_mul,sum_add_distrib]
    rw [sum_comm]
    simp [mul_assoc, ← mul_sum, moments, mul_ite, m]
  have fit : Affine ρ (fun x => h x - b x) := by
    have eq : (fun x => h x - b x) = (fun x => IntervalLaw.mean h + (-1) * g x) := by
      funext x
      unfold b IntervalLaw.center
      ring
    rw [eq]
    exact (Affine.constant _).add (ga.scale (-1))
  obtain ⟨c,β,eq⟩ := fit
  have repr (x) : h x = c + (∑ k, β k * ρ (x.val k)) + b x :=
    sub_eq_iff_eq_add.mp (eq x)
  exact ⟨c,β,b,repr,zero,orth,slope ρ j d hd h c β b repr zero orth⟩

#print axioms affine_sum
#print axioms affine_pair
#print axioms slope
#print axioms regress
end LocalFlags
