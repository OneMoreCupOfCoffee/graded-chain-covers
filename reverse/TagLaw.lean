import Aggregate
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Independent tags and a fixed number of revealed slots. -/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

def mean {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J] {p q : ℕ}

theorem mean_le {f g : A → ℝ} (le : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => le i) (Nat.cast_nonneg _)

theorem mean_nn {f : A → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_const [Nonempty A] (x : ℝ) : mean (fun _ : A => x) = x := by
  have pos : (0:ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm,mul_div_cancel_right₀ _ pos.ne']

theorem mean_scale (f : A → ℝ) (c : ℝ) : mean (fun i => c * f i) = c * mean f := by
  rw [mean,← mul_sum,mean,mul_div_assoc]

theorem mean_pair (f : A → B → ℝ) : mean (fun x : A × B => f x.1 x.2) =
    mean (fun a => mean (f a)) := by
  simp only [mean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  rw [div_div, mul_comm (Fintype.card B:ℝ)]

theorem mean_product [DecidableEq J] (f : J → A → ℝ) :
    mean (fun w : J → A => ∏ j, f j (w j)) = ∏ j, mean (f j) := by
  simp only [mean,← Fintype.prod_sum f,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fun,Nat.cast_pow]

abbrev Slot (J : Type) (p q : ℕ) := J ⊕ (Fin p ⊕ Fin q)
abbrev RowMap (J β : Type) (p q : ℕ) := Slot J p q ↪ β

def tagMass (J A : Type) [Fintype J] [Fintype A] : ℝ :=
  (1 / (Fintype.card A:ℝ)) ^ Fintype.card J

def tailWeight (t : Fin p → A → ℝ) (u : Fin q → A → ℝ)
    (w : Slot J p q → A) : ℝ :=
  (∏ i, t i (w (.inr (.inl i)))) * (∏ i, u i (w (.inr (.inr i))))

theorem reveal_tags [DecidableEq A] (d : J → A) (t : Fin p → A → ℝ) (u : Fin q → A → ℝ) :
    mean (fun w : Slot J p q → A =>
      if (∀ j, w (.inl j) = d j) then tailWeight t u w else 0) =
    tagMass J A * ((∏ i, mean (t i)) * ∏ i, mean (u i)) := by
  let φ : Slot J p q → A → ℝ := Sum.elim
    (fun j a => if a = d j then 1 else 0) (Sum.elim t u)
  have eq (w : Slot J p q → A) :
      (if (∀ j, w (.inl j) = d j) then tailWeight t u w else 0) =
        ∏ i, φ i (w i) := by
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
    simp only [φ,Sum.elim_inl,Sum.elim_inr,Fintype.prod_boole,tailWeight,ite_mul,one_mul,zero_mul]
  simp_rw [eq]
  rw [mean_product φ,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [φ,mean,tagMass]

#print axioms mean_le
#print axioms mean_nn
#print axioms mean_const
#print axioms mean_scale
#print axioms mean_pair
#print axioms mean_product
#print axioms reveal_tags
end
end Reversal
