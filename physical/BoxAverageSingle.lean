import BoxAverageBase
import BinomialPeak
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! For one cut, sum over unrestricted words by first fixing the set of active sites.
The reciprocal active count has a closed form, which controls the mean charge. -/
namespace BoxAverage
open Finset
open scoped Classical
noncomputable section

variable {I α : Type} [Fintype I]

def selected (a b : α) (y : I → α) : Finset I :=
  univ.filter fun i => y i = a ∨ y i = b

def localCharge (a b : α) (y : I → α) : ℝ :=
  1 / Real.sqrt (((selected a b y).card:ℝ) + 1)

variable [Fintype α]

private theorem count {a b : α} (ne : a ≠ b) (S : Finset I) :
    (univ.filter fun y : I → α => selected a b y = S).card =
      2^S.card * (Fintype.card α - 2)^(Fintype.card I - S.card) := by
  have e : (univ.filter fun y : I → α => selected a b y = S) =
      Fintype.piFinset (fun i => if i ∈ S then ({a,b}:Finset α) else ({a,b}:Finset α)ᶜ) := by
    ext y
    rw [mem_filter,and_iff_right (mem_univ _), Finset.ext_iff,Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [hi,selected]
  rw [e,Fintype.card_piFinset, ← prod_mul_prod_compl S]
  conv_rhs => rw [← card_compl, ← prod_const, ← prod_const]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [hi,ne]
  · apply prod_congr rfl
    intro i hi
    simp [mem_compl.mp hi,card_compl,ne,Nat.sub_sub]

private theorem layers (I : Type) [Fintype I] (f : ℕ → ℝ) :
    (∑ S : Finset I, f S.card) =
      ∑ k ∈ range (Fintype.card I+1), (Fintype.card I).choose k • f k := by
  have h := sum_powerset (univ : Finset I) (fun S => f S.card)
  simp only [sum_powersetCard _ _ f,card_univ] at h
  exact h

private theorem card_two {a b : α} (ne : a ≠ b) : 2 ≤ Fintype.card α := by
  simpa [ne] using (card_le_univ ({a,b} : Finset α))

theorem second_moment (I : Type) [Fintype I] {a b : α} (ne : a ≠ b) :
    (∑ y : I → α, localCharge a b y ^ 2) =
     ((Fintype.card α:ℝ)^(Fintype.card I+1) - ((Fintype.card α:ℝ)-2)^(Fintype.card I+1)) /
      (2*((Fintype.card I:ℝ)+1)) := by
  calc
    _ = ∑ S : Finset I, ∑ y : I → α, if selected a b y = S then
          (1:ℝ)/((S.card:ℝ)+1) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [localCharge,div_pow,Real.sq_sqrt (by positivity)]
      simp
    _ = ∑ S : Finset I, (2:ℝ)^S.card * ((Fintype.card α:ℝ)-2)^(Fintype.card I - S.card) /
            ((S.card:ℝ)+1) := by
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, count ne]
      push_cast [Nat.cast_sub (card_two ne)]
      ring
    _ = _ := by
      rw [layers I (fun k => (2:ℝ)^k * ((Fintype.card α:ℝ)-2)^(Fintype.card I-k)/((k:ℝ)+1)),
        ← Tickets.Deck.Space.binomial_average]
      apply sum_congr rfl
      intro k _
      rw [nsmul_eq_mul]
      ring

theorem single_bound (I : Type) [Fintype I] {a b : α} (ne : a ≠ b)
    {t : ℕ} (size : t ≤ Fintype.card I) :
    (∑ y : I → α, localCharge a b y) ≤
      (Fintype.card α:ℝ)^Fintype.card I * Real.sqrt ((Fintype.card α:ℝ)/(2*((t:ℝ)+1))) := by
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : I → α => (1:ℝ)) (localCharge a b)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fun, nsmul_eq_mul,
    mul_one,Nat.cast_pow] at c
  refine le_of_sq_le_sq (c.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), sq ((Fintype.card α:ℝ)^Fintype.card I),
    mul_assoc, second_moment I ne]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_div_assoc, ← pow_succ]
  have hn : 0 ≤ (Fintype.card α:ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast card_two ne)
  refine (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hn _)) (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by gcongr) (by positivity))

#print axioms second_moment
#print axioms single_bound
end
end BoxAverage
