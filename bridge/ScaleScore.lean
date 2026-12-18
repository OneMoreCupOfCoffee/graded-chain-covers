import Shift
import ProfilePack

/-!
A common centering and width keep every translated type in the linear
range of the clipped test. A unit surplus on the translation vector
then provides a fixed separation between the two normalized scores.
-/
namespace History
open Finset Types LocalFlags
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ} {h : (Fin r → P) → ℝ}

def center (h : (Fin r → P) → ℝ) (m : ℝ) := ∑ x : W r P, m * h x.val

def width (q K t : ℝ) := 13*q*K^3*t

theorem width_pos {q Z K t m : ℝ} (b : Budget q Z K t m) : 0 < width q K t := by
  have hq := b.q1
  have hk := b.k1
  have ht := b.t1
  unfold width
  positivity

theorem price_width {q Z K t m : ℝ} (b : Budget q Z K t m) :
    price q K * width q K t = t := by
  have hq := b.q1
  have hk := b.k1
  have pos : 0 < 13*q*K^3 := by positivity
  rw [price, width, ← mul_assoc, div_mul_cancel₀ _ pos.ne', one_mul]

theorem score_bounds (hh : ∀ x, |h x| ≤ 1) {m : ℝ} {Z K t : ℕ}
    (b : Budget (Fintype.card (W r P)) Z K t m)
    {c : W r P → ℕ} (hc : Shell.close m (13*K^3*(t : ℝ)) c) :
    |onType h (center h m) (width (Fintype.card (W r P)) K t) c| ≤ 1 := by
  rw [onType, abs_div, abs_of_pos (width_pos b), div_le_iff₀ (width_pos b),
    one_mul, center, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : W r P, 13*K^3*(t : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hh x.val)).trans (hc x)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, width]
      ring

theorem score_gain {m : ℝ} {Z K t : ℕ}
    (b : Budget (Fintype.card (W r P)) Z K t m)
    {a c : W r P → ℕ} {z : W r P → ℤ}
    (surplus : 1 ≤ ∑ x, (z x : ℝ) * h x.val)
    (up : ∀ x, (a x : ℝ) - c x = (t : ℝ) * z x) :
    price (Fintype.card (W r P)) K ≤
      onType h (center h m) (width (Fintype.card (W r P)) K t) a -
      onType h (center h m) (width (Fintype.card (W r P)) K t) c := by
  rw [onType, onType, ← sub_div, sub_sub_sub_cancel_right, le_div_iff₀ (width_pos b),
    price_width b, ← sum_sub_distrib]
  refine (le_mul_of_one_le_right (Nat.cast_nonneg t) surplus).trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_mul, up, mul_assoc]

#print axioms width_pos
#print axioms price_width
#print axioms score_bounds
#print axioms score_gain
end
end History
