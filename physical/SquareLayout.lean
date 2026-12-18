import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Fitting large square rows for every sufficiently large site count.
A fixed reserve is allowed, and the entire remainder including this
reserve is at most the size of one ordinary row. -/
namespace Tickets.Deck.Space

theorem square_gap {B g M d : ℕ} (hg : 0 < g) (hd : 0 < d) (wide : 3*B+M ≤ d) :
    B*(g*(d+1))^2 + M ≤ B*(g*d)^2 + (g*d)^2 := by
  have low : M ≤ g^2*(M*d) := le_trans (Nat.le_mul_of_pos_right M hd)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos hg))
  have grow : B*(2*d+1)+M*d ≤ d*d := by
    calc
      _ ≤ B*(3*d)+M*d := Nat.add_le_add_right (Nat.mul_le_mul_left B (by omega)) _
      _ = (3*B+M)*d := by ring
      _ ≤ d*d := Nat.mul_le_mul_right d wide
  calc
    _ ≤ B*(g*(d+1))^2 + g^2*(M*d) := Nat.add_le_add_left low _
    _ = B*(g*d)^2 + g^2*(B*(2*d+1)+M*d) := by ring
    _ ≤ B*(g*d)^2 + g^2*(d*d) := Nat.add_le_add_left (Nat.mul_le_mul_left _ grow) _
    _ = _ := by ring

theorem square_layout (B g M d₀ : ℕ) (hB : 12 ≤ B) (hg : 0 < g) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ d : ℕ, d₀ ≤ d ∧ 0 < d ∧
      B*(g*d)^2 + M ≤ n ∧ n - B*(g*d)^2 ≤ (g*d)^2 ∧
      5*n ≤ 6*B*(g*d)^2 ∧ 3*M ≤ 2*n := by
  let D := 3*B+M+d₀+1
  refine ⟨D+3*M+B*(g*D)^2+M,?_⟩
  intro n hn
  let fits (d : ℕ) := B*(g*d)^2 + M ≤ n
  let d := Nat.findGreatest fits n
  have start : fits D := by unfold fits; omega
  have le : D ≤ n := by omega
  have big : D ≤ d := Nat.le_findGreatest le start
  have ok : B*(g*d)^2 + M ≤ n := Nat.findGreatest_spec (P:=fits) le start
  have wide : 3*B+M ≤ d := by unfold D at big; omega
  have hd : 0 < d := by omega
  have next : n < B*(g*(d+1))^2 + M := by
    by_contra! h
    have small : d+1 ≤ n := by
      have t : 0 < g*(d+1) := by positivity
      calc
        _ ≤ g*(d+1) := Nat.le_mul_of_pos_left _ hg
        _ ≤ (g*(d+1))^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ t
        _ ≤ B*(g*(d+1))^2 := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ n := by omega
    exact Nat.findGreatest_is_greatest (P:=fits) (show d < d+1 by omega) small h
  have gap := next.trans_le (square_gap hg hd wide)
  have factor := Nat.mul_le_mul_right ((g*d)^2) hB
  unfold D at big
  refine ⟨d,by omega,hd,ok,by omega,?_,by omega⟩
  rw [mul_assoc 6 B]
  omega

theorem square_span {s d n : ℕ} (T : ℕ)
    (hn : 5*n ≤ 6*s^160*(s^48*d)^2) :
    (T:ℝ) * Real.sqrt (n:ℝ) ≤ ((s^128:ℕ):ℝ) * ((2*T*d:ℕ):ℝ) := by
  have scale : s^160*(s^48*d)^2 = (s^128*d)^2 := by ring
  rw [mul_assoc 6,scale] at hn
  have h : n ≤ (2*(s^128*d))^2 := by
    rw [mul_pow 2]
    omega
  have h' : (n:ℝ) ≤ ((2*(s^128*d):ℕ):ℝ)^2 := by exact_mod_cast h
  have bound := Real.sqrt_le_iff.mpr ⟨by positivity,h'⟩
  refine (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg T)).trans_eq ?_
  push_cast
  ring

#print axioms square_gap
#print axioms square_layout
#print axioms square_span
end Tickets.Deck.Space
