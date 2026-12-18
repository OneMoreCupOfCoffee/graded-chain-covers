import RationalWeights
import TicketMultiplicity
import Mathlib.Algebra.BigOperators.Field

/-! The interval tests are exactly the existence of a finite, uniform
ticket distribution with the required affine displacement at every cut.
All cuts have the same ticket count. -/
namespace Tickets
open Finset LocalFlags
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

def inc {j : Fin r} (e : Step P j) (x : W r P) : ℝ :=
  Flux.edge (fun p : Step P j => p.val.1) (fun p => p.val.2) e x

structure Deck (rank : P → ℕ) (r : ℕ) where
  D : ℕ
  pos : 0 < D
  draw : ∀ j : Fin r, Fin D → Step P j
  m : ∀ j : Fin r, Step P j → ℕ
  d : Fin r → W r P → ℝ
  dual : ∀ j, Dual (fun x => (rank x:ℝ)) j (d j)
  count : ∀ j e, (univ.filter (fun t => draw j t = e)).card = m j e
  total : ∀ j, ∑ e, m j e = D
  transport : ∀ j x, d j x = ∑ e, ((m j e:ℝ) / D) * inc e x
  uniform : ∀ j x, d j x = (∑ t, inc (draw j t) x) / D

theorem Deck.law {rank : P → ℕ} (A : Deck rank r) (j : Fin r) : Law j (A.d j) := by
  refine ⟨fun e => (A.m j e:ℝ)/A.D,fun e => by positivity,?_,A.transport j⟩
  rw [← sum_div,← Nat.cast_sum,A.total,div_self (by exact_mod_cast A.pos.ne')]

variable [BoundedOrder P] [Nontrivial P]

theorem of_admits (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x+1)
    (ok : Admits (fun x => (rank x:ℝ)) r) : Nonempty (Deck rank r) := by
  unfold Admits at ok
  choose d dual law using ok
  have each (j : Fin r) : ∃ q : Step P j → ℚ,
      (∀ e, 0 ≤ (q e:ℝ)) ∧ (∑ e, (q e:ℝ)) = 1 ∧
      ∀ x, d j x = ∑ e, (q e:ℝ) * inc e x :=
    rational_weights (fun p : Step P j => p.val.1) (fun p => p.val.2) (d j)
      (rational_dual rank step j (d j) (dual j)) (law j)
  choose q nn sum eq using each
  obtain ⟨D,pos,m,total,mult⟩ := multiplicities q nn sum
  choose draw rep count using fun j => replicate (m j) (total j)
  have hD : (D:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  refine ⟨⟨D,pos,draw,m,d,dual,?_,total,?_,?_⟩⟩
  · intro j e
    refine Eq.trans ?_ (count j e)
    exact congrArg Finset.card (Finset.ext fun i => by simp)
  · intro j x
    rw [eq]
    refine sum_congr rfl fun e _ => ?_
    rw [mult,mul_div_cancel_left₀ _ hD]
  intro j x
  rw [rep j (fun e => inc e x),eq]
  simp only [mult,mul_assoc,← mul_sum,mul_div_cancel_left₀ _ hD]

theorem deck_iff (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x+1)
    (hr : 2 ≤ r) : Tests (fun x => (rank x:ℝ)) r ↔ Nonempty (Deck rank r) := by
  have unit : ∀ x y : P, x ⋖ y → (rank y:ℝ) - rank x = 1 := by
    intro x y h
    rw [step x y h,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  rw [← criterion _ unit hr]
  refine ⟨of_admits rank step,?_⟩
  rintro ⟨A⟩ j
  exact ⟨A.d j,A.dual j,A.law j⟩

#print axioms Deck.law
#print axioms of_admits
#print axioms deck_iff
end
end Tickets
