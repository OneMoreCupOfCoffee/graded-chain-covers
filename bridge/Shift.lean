import Shell
import MovePrice

/-!
Integer translation of all histograms in the central part of a profile.
The same sign prices the entire translation because the dual is affine.
-/
namespace Shell
open Types Finset
open scoped Classical
noncomputable section
variable {X J : Type} [Fintype X] {n K t : ℕ} {R : X → J → ℕ} {u : J → ℕ}
  {c : X → ℕ} {Z : ℕ}

def close (m w : ℝ) (c : X → ℕ) := ∀ x, |(c x : ℝ) - m| ≤ w

def move (z : X → ℤ) (p : ℤ) (c : X → ℕ) (x : X) := ((c x : ℤ) + p*z x).toNat

def changed (z : X → ℤ) (p : ℤ) (c d : X → ℕ) :=
  ∀ x, (d x : ℝ) - c x = p * (z x : ℝ)

theorem centered (hc : c ∈ shell R n u K t) :
    close ((n : ℝ)/Fintype.card X) (12*K^3*(t : ℝ)) c := by
  intro x
  obtain ⟨hu,g⟩ := mem_shell.mp hc
  have sz : ∑ y, (c y : ℝ) = n := by exact_mod_cast (mem_layer.mp hu).1
  have pos : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
  have a := sum_le_sum (s:=univ) (fun y _ => g y x)
  have b := sum_le_sum (s:=univ) (fun y _ => g x y)
  simp only [sum_const,card_univ,smul_eq_mul,sum_add_distrib] at a b
  have aa := Nat.cast_le (α:=ℝ) |>.mpr a
  have bb := Nat.cast_le (α:=ℝ) |>.mpr b
  push_cast at aa bb
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ pos]
    linarith only [aa,sz]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ pos]
    linarith only [bb,sz]

theorem sum_change {z : X → ℤ} {p : ℤ} {d : X → ℕ} (h : changed z p c d)
    (f : X → ℝ) :
    (∑ x, (d x : ℝ)*f x) - (∑ x, (c x : ℝ)*f x) = p * ∑ x, (z x : ℝ)*f x := by
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_mul,h,mul_assoc]

theorem size_eq {z : X → ℤ} {p : ℤ} {d : X → ℕ} (h : changed z p c d)
    (hz : ∑ x, (z x : ℝ) = 0) : size d = size c := by
  have a := sum_change h (fun _ => 1)
  simp only [mul_one,hz,mul_zero,sub_eq_zero] at a
  unfold size
  exact_mod_cast a

theorem slide {p : ℤ} {z : X → ℤ} {m : ℝ} (b : Budget (Fintype.card X) Z K t m)
    (hz : ∀ x, |(z x : ℝ)| ≤ Z) (hp : |(p : ℝ)| = t)
    (h : close m (12*K^3*(t : ℝ)) c) :
    changed z p c (move z p c) ∧ close m (13*K^3*(t : ℝ)) (move z p c) ∧
      ∀ x, |(move z p c x : ℝ) - c x| ≤ (Z : ℝ)*t := by
  have v (x) : |(p : ℝ)*(z x : ℝ)| ≤ (Z : ℝ)*t := by
    rw [abs_mul,hp,mul_comm]
    exact mul_le_mul_of_nonneg_right (hz x) (by positivity)
  have aux (x) : |((c x : ℝ) + p*(z x : ℝ)) - m| ≤ 13*K^3*(t : ℝ) := by
    have ht := mul_le_mul_of_nonneg_right b.zle (Nat.cast_nonneg (α:=ℝ) t)
    rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (by linarith only [ht,h x,v x])
  have eq (x) : (move z p c x : ℝ) = c x + p*(z x : ℝ) := by
    have nn : 0 ≤ (c x : ℝ) + p*(z x : ℝ) := by
      linarith only [b.room,(abs_le.mp (aux x)).1,b.pos]
    have ni : 0 ≤ (c x : ℤ) + p*z x := by exact_mod_cast nn
    unfold move
    exact_mod_cast Int.toNat_of_nonneg ni
  refine ⟨fun x => by rw [eq,add_sub_cancel_left],fun x => ?_,fun x => ?_⟩
  · rw [eq]; exact aux x
  · rw [eq,add_sub_cancel_left]; exact v x

theorem positive {m : ℝ} (b : Budget (Fintype.card X) Z K t m)
    (h : close m (13*K^3*(t : ℝ)) c) (x : X) : 0 < c x := by
  have : 0 < (c x : ℝ) := by linarith only [b.pos,b.room,(abs_le.mp (h x)).1]
  exact_mod_cast this

#print axioms centered
#print axioms sum_change
#print axioms size_eq
#print axioms slide
#print axioms positive
end
end Shell
