import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounds uniform as s grows, with d sufficiently large depending
on s. No relation between their growth rates is assumed. -/
namespace PowerRate
open Finset Filter
noncomputable section

abbrev Idx := ℕ × ℕ
def large : Filter Idx := (atTop : Filter ℕ).curry atTop
def weight (a b : ℤ) (i : Idx) := (i.1:ℝ)^a * (i.2:ℝ)^b
def Growth (f : Idx → ℝ) (a b : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in large, |f i| ≤ C * weight a b i

theorem positive : ∀ᶠ i in large, 0 < (i.1:ℝ) ∧ 0 < (i.2:ℝ) := by
  rw [large,eventually_curry_iff]
  filter_upwards [eventually_gt_atTop 0] with s hs
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact ⟨Nat.cast_pos.mpr hs,Nat.cast_pos.mpr hd⟩

namespace Growth
variable {f g : Idx → ℝ} {a b c d : ℤ}

theorem const (v : ℝ) : Growth (fun _ => v) 0 0 := by
  refine ⟨|v|+1,by positivity,Eventually.of_forall fun i => ?_⟩
  simpa only [weight,zpow_zero,mul_one] using le_add_of_nonneg_right (a:=|v|) zero_le_one

theorem add (hf : Growth f a b) (hg : Growth g a b) :
    Growth (fun i => f i + g i) a b := by
  obtain ⟨C,hC,F⟩ := hf
  obtain ⟨D,hD,G⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [F,G] with i u v
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add u v)

theorem mul (hf : Growth f a b) (hg : Growth g c d) :
    Growth (fun i => f i * g i) (a+c) (b+d) := by
  obtain ⟨C,hC,F⟩ := hf
  obtain ⟨D,hD,G⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [F,G,positive] with i u v p
  rw [abs_mul]
  apply (mul_le_mul u v (abs_nonneg _) ((abs_nonneg _).trans u)).trans_eq
  unfold weight
  rw [zpow_add₀ p.1.ne',zpow_add₀ p.2.ne']
  ring

theorem over (hf : Growth f a b) (hg : Growth (fun i => (g i)⁻¹) c d) :
    Growth (fun i => f i / g i) (a+c) (b+d) := by
  simp only [div_eq_mul_inv]
  exact hf.mul hg

theorem div_const (hf : Growth f a b) (u : ℝ) :
    Growth (fun i => f i / u) a b := by
  simpa only [div_eq_mul_inv,add_zero] using hf.mul (const u⁻¹)

theorem pow (hf : Growth f a b) (n : ℕ) :
    Growth (fun i => f i ^ n) (a*n) (b*n) := by
  induction n with
  | zero => simp only [pow_zero,Nat.cast_zero,mul_zero]; exact const 1
  | succ n ih =>
    simp only [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul hf

theorem abs (hf : Growth f a b) : Growth (fun i => |f i|) a b := by
  simpa only [Growth,abs_abs] using hf

theorem raiseTo (hf : Growth f a b) (a' : ℤ) (ha : a ≤ a') :
    Growth f a' b := by
  obtain ⟨C,hC,F⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [F,positive] with i u p
  have h : 1 ≤ (i.1:ℝ) := by exact_mod_cast (Nat.cast_pos.mp p.1 : 1 ≤ i.1)
  exact u.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ h ha) (zpow_nonneg p.2.le _)) hC.le)

theorem sum {J : Type} (s : Finset J) (F : J → Idx → ℝ)
    (h : ∀ j ∈ s, Growth (F j) a b) :
    Growth (fun i => ∑ j ∈ s, F j i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [positive] with i hi
    obtain ⟨p,q⟩ := hi
    unfold weight
    rw [abs_zero,one_mul]
    exact mul_nonneg (zpow_nonneg p.le _) (zpow_nonneg q.le _)
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms const
#print axioms add
#print axioms mul
#print axioms over
#print axioms div_const
#print axioms pow
#print axioms abs
#print axioms raiseTo
#print axioms sum
end Growth
#print axioms positive
end
end PowerRate
