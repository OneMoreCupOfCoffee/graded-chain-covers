import IntegralDual
import MonotoneFit
import ProfilePack
import Shell

/-!
A failed interval test yields one integer displacement on the actual
alphabet. Pairing it with a binary witness produces an integer surplus
at least one. Its pairing with a histogram is fixed throughout any
one layer because it is affine in the rank features.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

structure Schedule (rank : P → ℕ) (j : Fin r) (h : (Fin r → P) → ℝ)
    (z : W r P → ℤ) (L Z : ℕ) : Prop where
  lpos : 0 < L
  zpos : 0 < Z
  bound : ∀ x, |(z x : ℝ)| ≤ Z
  mono : Bins.MonoAt j h
  unit : ∀ x, |h x| ≤ 1
  surplus : 1 ≤ ∑ x, (z x : ℝ) * h x.val
  zero : (∑ x, (z x : ℝ)) = 0
  moment : ∀ k, (∑ x, (z x : ℝ) * rank (x.val k)) = if j = k then -(L : ℝ) else 0
  fixed : ∀ c d : W r P → ℕ, Shell.size c = Shell.size d →
    Shell.profile (History.ranks rank r) c = Shell.profile (History.ranks rank r) d →
    (∑ x, (z x : ℝ) * c x) = ∑ x, (z x : ℝ) * d x

theorem affine_fixed (rank : P → ℕ) (f : W r P → ℝ)
    (aff : Affine (fun x => (rank x : ℝ)) f)
    (c d : W r P → ℕ) (sz : Shell.size c = Shell.size d)
    (pf : Shell.profile (History.ranks rank r) c = Shell.profile (History.ranks rank r) d) :
    (∑ x, f x * c x) = ∑ x, f x * d x := by
  obtain ⟨a,b,eq⟩ := aff
  have sizes : (∑ x, (c x : ℝ)) = ∑ x, (d x : ℝ) := by
    unfold Shell.size at sz
    exact_mod_cast sz
  have ranks (k : Fin r) :
      (∑ x, (c x : ℝ) * (rank (x.val k) : ℝ)) =
        ∑ x, (d x : ℝ) * (rank (x.val k) : ℝ) := by
    have e := congrFun pf k
    unfold Shell.profile History.ranks at e
    exact_mod_cast e
  simp only [eq]
  rw [affine_pair (fun p => (rank p : ℝ)) a b (fun x => (c x : ℝ)),
      affine_pair (fun p => (rank p : ℝ)) a b (fun x => (d x : ℝ)),sizes]
  simp only [ranks]

theorem surplus_of_binary (z : W r P → ℤ) (H : (Fin r → P) → Bool)
    (pos : 0 < ∑ x, (z x : ℝ) * yes H x.val) :
    1 ≤ ∑ x, (z x : ℝ) * yes H x.val := by
  let v : ℤ := ∑ x, if H x.val then z x else 0
  have eq : (∑ x, (z x : ℝ) * yes H x.val) = (v : ℝ) := by
    simp [v,yes,mul_ite]
  rw [eq] at pos ⊢
  have p : 0 < v := by exact_mod_cast pos
  exact_mod_cast (show (1:ℤ) ≤ v by omega)

variable [BoundedOrder P] [Nontrivial P]

theorem schedule (rank : P → ℕ) (step : ∀ x y, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) (fail : ¬ Tests (fun x => (rank x : ℝ)) r) :
    ∃ j : Fin r, ∃ h z L Z, Schedule rank j h z L Z := by
  have jump (x y : P) (xy : x ⋖ y) : (rank y : ℝ) - (rank x : ℝ) = 1 := by
    rw [step x y xy,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  obtain ⟨j,d,H,hd,hm,hp⟩ := binary _ jump hr fail
  obtain ⟨L,hl,z,eq⟩ := integral rank step j d hd
  let Z := (∑ x, (z x).natAbs) + 1
  refine ⟨j,yes H,z,L,Z,⟨hl,Nat.succ_pos _,?_,hm,?_,?_,?_,?_,?_⟩⟩
  · intro x
    have hx : (z x).natAbs ≤ Z :=
      (single_le_sum (f := fun y => (z y).natAbs) (fun y _ => Nat.zero_le _) (mem_univ x)).trans
        (Nat.le_succ _)
    have e : |z x| ≤ (Z:ℤ) := by rw [abs_le]; omega
    exact_mod_cast e
  · intro x
    unfold yes
    split <;> norm_num
  · apply surplus_of_binary
    simp only [eq,mul_assoc,← mul_sum,mul_comm (d _) (yes H _)]
    exact mul_pos (by positivity) hp
  · simp only [eq,← mul_sum,hd.2.1,mul_zero]
  · intro k
    simp only [eq,mul_assoc,← mul_sum,hd.2.2]
    split <;> simp
  · apply affine_fixed
    have e : (fun x => (z x : ℝ)) = (fun x => L*d x) := funext eq
    rw [e]
    exact hd.1.scale L

#print axioms affine_fixed
#print axioms surplus_of_binary
#print axioms schedule
end LocalFlags
