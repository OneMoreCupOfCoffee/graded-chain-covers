import Adaptive
import Bins
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Cover weights can be divided arbitrarily among chains.
Each strict flag needs one unit on chains containing all its states.
Both the adaptive lower bound and the score boxes constrain this relaxation.
-/
namespace Fractional
open FlagWords Finset
open scoped Classical
noncomputable section
universe u v
variable {I : Type v} [Fintype I] {X : Type u} [PartialOrder X]

theorem packing {T : Type*} (S : Finset T) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hit : T → I → Prop) [∀ a i, Decidable (hit a i)]
    (cover : ∀ a ∈ S, 1 ≤ ∑ i, if hit a i then w i else 0)
    (unique : ∀ i, ∀ a ∈ S, ∀ b ∈ S, hit a i → hit b i → a = b) :
    (S.card : ℝ) ≤ ∑ i, w i := by
  calc
    _ = ∑ _a ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ a ∈ S, ∑ i, if hit a i then w i else 0 := sum_le_sum cover
    _ = ∑ i, ∑ a ∈ S, if hit a i then w i else 0 := sum_comm
    _ ≤ ∑ i, w i := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have small : (S.filter fun a => hit a i).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact unique i a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
          (mem_filter.mp ha).2 (mem_filter.mp hb).2
      exact mul_le_of_le_one_left (hw i) (by exact_mod_cast small)

def Covers (r : ℕ) (C : I → Finset X) (w : I → ℝ) : Prop :=
  (∀ i, Chain (C i)) ∧ (∀ i, 0 ≤ w i) ∧
  ∀ f : Fin r → X, StrictMono f →
    1 ≤ ∑ i, if ∀ j, f j ∈ C i then w i else 0

theorem pair_cover {C : I → Finset X} {w : I → ℝ} (hf : Covers 2 C w)
    {x y : X} (lt : x < y) : 1 ≤ ∑ i, if x ∈ C i ∧ y ∈ C i then w i else 0 := by
  let f : Fin 2 → X := fun j => if j = 0 then x else y
  have hm : StrictMono f := by
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    simpa [ha,hb,f] using lt
  simpa [Fin.forall_fin_two,f] using hf.2.2 f hm

open Adaptive in
theorem adaptive [Fintype X] {C : I → Finset X} {w : I → ℝ}
    (hf : Covers 2 C w) {rank : X → ℕ} (hr : StrictMono rank) (t : ℕ) (k : X → ℕ) :
    ((∑ y ∈ seconds rank t, (firsts rank y (k y)).card : ℕ) : ℝ) ≤ ∑ i, w i := by
  rw [← selected_card]
  refine packing (selected rank t k) w hf.2.1
    (fun p i => p.2 ∈ C i ∧ p.1 ∈ C i) ?_ ?_
  · intro p hp
    exact pair_cover hf (mem_selected.mp hp).2.1
  · intro i a ha b hb
    exact selected_unique hr (hf.1 i) ha hb

open Bins in
theorem box {r n : ℕ} {C : I → Finset (Fin n → X)} {w : I → ℝ}
    (hf : Covers r C w) {rk : X → ℤ} (hr : StrictMono rk)
    {j : Fin r} {h : (Fin r → X) → ℝ} (hh : MonoAt j h)
    {ε : ℝ} (he : 0 ≤ ε) (v : Fin r → ℤ) (a : ℝ)
    (S : Finset (Fin r → Fin n → X))
    (inside : ∀ x ∈ S, StrictMono x ∧ (∀ l, l ≠ j → total rk (x l) = v l) ∧
      a ≤ score rk j h ε x ∧ score rk j h ε x < a + 1) :
    (S.card : ℝ) ≤ ∑ i, w i := by
  refine packing S w hf.2.1 (fun x i => ∀ l, x l ∈ C i) ?_ ?_
  · intro x hx
    refine (hf.2.2 x (inside x hx).1).trans (sum_le_sum (fun i _ => ?_))
    by_cases covered : ∀ j, x j ∈ C i <;> simp [covered]
  · intro i x hx y hy hxC hyC
    exact half_open_unique hr hh he (fun l => hf.1 i _ (hxC l) _ (hyC l))
      (fun l hl => ((inside x hx).2.1 l hl).trans ((inside y hy).2.1 l hl).symm)
      a (inside x hx).2.2 (inside y hy).2.2

#print axioms packing
#print axioms pair_cover
#print axioms adaptive
#print axioms box
end
end Fractional
