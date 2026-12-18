import Envelope
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-! Uniform square bound on every binomial layer and the exact sum
of the reciprocal active count over the unrestricted alphabet. -/
namespace Tickets.Deck.Space
open Finset

private theorem even_peak (n : ℕ) :
    (2*n+1)*n.centralBinom^2 ≤ (2^(2*n))^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)^2 by positivity)
    calc
      _ = (2*(n+1)+1)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = (2*(n+1)+1)*(2*(2*n+1)*n.centralBinom)^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
      _ ≤ 16*(n+1)^2*((2*n+1)*n.centralBinom^2) := by
        exact le_of_le_of_eq (Nat.le_add_right _ (4*(2*n+1)*n.centralBinom^2)) (by ring)
      _ ≤ 16*(n+1)^2*(2^(2*n))^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [show 2*n.succ = 2*n+2 by omega, pow_add]; ring

theorem binomial_peak (f k : ℕ) : (f+1)*(f.choose k)^2 ≤ (2^f)^2 := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, f = 2*n ∨ f = 2*n+1 := ⟨f/2, by omega⟩
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.choose_le_centralBinom k n) 2)).trans
      (even_peak n)
  have peak := Nat.choose_le_middle k (2*n+1)
  rw [show (2*n+1)/2 = n by omega] at peak
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left peak 2)).trans ?_
  have c : (n+1).centralBinom = 2*(2*n+1).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose,show 2*(n+1) = 2*n+1+1 by omega,
      Nat.choose_succ_succ',Nat.choose_symm_half,two_mul ((2*n+1).choose n)]
  have h := even_peak (n+1)
  rw [c,show 2*(n+1) = 2*n+1+1 by omega,pow_succ 2 (2*n+1)] at h
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4 by decide)
  calc
    _ = (2*n+1+1)*(2*(2*n+1).choose n)^2 := by ring
    _ ≤ (2*n+1+1+1)*(2*(2*n+1).choose n)^2 :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ ≤ _ := h.trans_eq (by ring)

theorem binomial_average (g : ℕ) (q : ℝ) :
    (∑ k ∈ range (g+1), (g.choose k:ℝ)*2^k*(q-2)^(g-k)/((k:ℝ)+1)) =
      (q^(g+1)-(q-2)^(g+1))/(2*((g:ℝ)+1)) := by
  have hp := add_pow (2:ℝ) (q-2) (g+1)
  rw [show 2+(q-2) = q by ring,sum_range_succ'] at hp
  rw [eq_div_iff (by positivity : 2*((g:ℝ)+1) ≠ 0),sum_mul,eq_sub_iff_add_eq,hp]
  simp only [pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]
  congr 1
  apply sum_congr rfl
  intro k _
  have h : ((g:ℝ)+1)*(g.choose k:ℝ) = ((g+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq g k
  rw [Nat.add_sub_add_right,pow_succ 2 k,div_mul_eq_mul_div,div_eq_iff (by positivity)]
  linear_combination (2*2^k*(q-2)^(g-k)) * h

#print axioms binomial_peak
#print axioms binomial_average
end Tickets.Deck.Space
