import MarkPrice

/-!
Moving from an initial high count k to any count u in the same band
costs at most |k-u| adjacent ratios. Either endpoint can be the initial
one. Only the deviation at that endpoint is needed for the estimate.
-/
namespace Reversal.Box
open Finset
open scoped Classical
noncomputable section

theorem central_up {f k u : ℕ} {b : ℝ} (hb : 0 ≤ b) (ku : k ≤ u) (uf : u ≤ f)
    (price : b * ((f:ℝ)-k) ≤ k + 1) :
    b^(u-k) ≤ (f.choose k : ℝ) / f.choose u := by
  have step : b * ((f-k:ℕ) : ℝ) ≤ (u:ℝ) - ((u-k:ℕ):ℝ) + 1 := by
    rw [Nat.cast_sub (ku.trans uf),Nat.cast_sub ku]
    linarith
  have fits : u-k ≤ f-k := Nat.sub_le_sub_right uf k
  refine le_trans (price_choose hb (Nat.sub_le u k) fits step) (le_of_eq ?_)
  have h := Nat.choose_mul (n:=f) ku
  rw [← Nat.choose_symm ku] at h
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero fits))
    (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero uf))).mpr
  rw [mul_comm]
  exact_mod_cast h

theorem central_factor {f k u w : ℕ} {b : ℝ} (hb : 0 ≤ b) (cap : b ≤ 1)
    (kf : k ≤ f) (uf : u ≤ f) (near : k ≤ u+w ∧ u ≤ k+w)
    (up : b * ((f:ℝ)-k) ≤ k + 1) (down : b * k ≤ (f:ℝ)-k+1) :
    b^w ≤ (f.choose k : ℝ) / f.choose u := by
  rcases le_total k u with ku|uk
  · exact (pow_le_pow_of_le_one hb cap (by omega : u-k ≤ w)).trans
      (central_up hb ku uf up)
  have rev : b * ((f:ℝ) - ((f-k:ℕ):ℝ)) ≤ ((f-k:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub kf,sub_sub_cancel]
    exact down
  have cost := central_up hb (Nat.sub_le_sub_left uk f) (Nat.sub_le f u) rev
  rw [Nat.choose_symm kf,Nat.choose_symm uf] at cost
  exact (pow_le_pow_of_le_one hb cap (by omega : f-u-(f-k) ≤ w)).trans cost

theorem central_near_middle {f k u w : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (small : δ ≤ 1/2)
    (kf : k ≤ f) (uf : u ≤ f) (near : k ≤ u+w ∧ u ≤ k+w)
    (bal : |2 * (k:ℝ) - f| ≤ δ * f) :
    (1-2*δ)^w ≤ (f.choose k : ℝ) / f.choose u := by
  have b : 0 ≤ 1-2*δ := by linarith
  obtain ⟨hl,hu⟩ := abs_le.mp bal
  have e : (1-2*δ) * ((1+δ)*f/2) ≤ (1-δ)*f/2 := by
    linarith [show 0 ≤ δ^2*f by positivity]
  apply central_factor b (by linarith) kf uf near
  · exact (mul_le_mul_of_nonneg_left (by linarith : (f:ℝ)-k ≤ (1+δ)*f/2) b).trans
      (e.trans (by linarith))
  exact (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ) ≤ (1+δ)*f/2) b).trans
    (e.trans (by linarith))

variable {X M J : Type} [DecidableEq X] {p q : ℕ} [Fintype J]

theorem central_regular (r : Box M J X p q) (u : J → ℕ) (w : ℕ)
    {δ : ℝ} (hd : 0 ≤ δ) (small : δ ≤ 1/2)
    (init : ∀ j, r.initial j ≤ (r.sites (.inr (.inl j))).card)
    (peak : ∀ j, u j ≤ (r.sites (.inr (.inl j))).card)
    (count : ∀ j, r.pieces j = (r.sites (.inr (.inl j))).card.choose (u j))
    (near : ∀ j, r.initial j ≤ u j+w ∧ u j ≤ r.initial j+w)
    (bal : ∀ j, |2 * (r.initial j : ℝ) - (r.sites (.inr (.inl j))).card| ≤
      δ * (r.sites (.inr (.inl j))).card) :
    (1-2*δ) ^ (w * Fintype.card J) ≤ r.central := by
  rw [pow_mul,← card_univ,← prod_const]
  unfold central
  refine prod_le_prod₀ (fun _ _ => pow_nonneg (by linarith) _) fun j _ => ?_
  rw [count j]
  exact central_near_middle hd small (init j) (peak j) (near j) (bal j)

#print axioms central_up
#print axioms central_factor
#print axioms central_near_middle
#print axioms central_regular
end
end Reversal.Box
