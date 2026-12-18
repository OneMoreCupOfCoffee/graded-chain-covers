import BridgeSchedule
import EveryCut

/-!
An outcome with a negative fitted coefficient yields a displacement at
that same cut. The score in the schedule is the original binary outcome.
In a branching prerequisite order this works at every prescribed cut.
-/

namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P] {r : ℕ}

theorem binary_schedule_of_reversal (rank : P → ℕ)
    (step : ∀ x y, x ⋖ y → rank y = rank x + 1)
    (j : Fin r) (H : (Fin r → P) → Bool) (rev : Reverses (fun x => (rank x : ℝ)) j H) :
    ∃ z L Z, Schedule rank j (yes H) z L Z := by
  have jump (x y : P) (xy : x ⋖ y) : (rank y : ℝ) - (rank x : ℝ) = 1 := by
    rw [step x y xy,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
  obtain ⟨d,hd,_⟩ := dual_unique _ jump j
  obtain ⟨mono,⟨c,β,opt⟩,neg⟩ := rev
  have hp : 0 < ∑ x : W r P, yes H x.val * d x := by
    have hn := neg c β opt
    rw [(coefficients _ jump j d hd (fun x => yes H x.val)).2 c β opt] at hn
    exact neg_neg_iff_pos.mp hn
  obtain ⟨L,hl,z,eq⟩ := integral rank step j d hd
  let Z := (∑ x, (z x).natAbs) + 1
  refine ⟨z,L,Z,⟨hl,Nat.succ_pos _,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    have hx : (z x).natAbs ≤ Z :=
      (single_le_sum (f := fun y => (z y).natAbs) (fun y _ => Nat.zero_le _) (mem_univ x)).trans
        (Nat.le_succ _)
    have e : |z x| ≤ (Z:ℤ) := by rw [abs_le]; omega
    exact_mod_cast e
  · intro a b same le
    apply mono
    intro k
    by_cases e : k = j
    · exact e.symm ▸ le
    · exact (same k e).le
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

theorem schedule_of_reversal (rank : P → ℕ) (step : ∀ x y, x ⋖ y → rank y = rank x + 1)
    (j : Fin r) (H : (Fin r → P) → Bool) (rev : Reverses (fun x => (rank x : ℝ)) j H) :
    ∃ h z L Z, Schedule rank j h z L Z :=
  ⟨yes H,binary_schedule_of_reversal rank step j H rev⟩

#print axioms binary_schedule_of_reversal
#print axioms schedule_of_reversal
end LocalFlags

namespace Tasks
open LocalFlags
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A] {r : ℕ}

noncomputable def taskRank (s : DownSet A) : ℕ := (Finset.univ.filter (fun a => a ∈ s)).card

theorem taskRank_step (x y : DownSet A) (h : x ⋖ y) : taskRank y = taskRank x + 1 := by
  have t : (taskRank y : ℝ) - (taskRank x : ℝ) = 1 := step x y h
  have e : (taskRank y : ℝ) = (taskRank x : ℝ) + 1 := by linarith only [t]
  exact_mod_cast e

theorem branch_schedule [Nonempty A] (hr : 2 ≤ r) (fork : ¬ Chains A) (j : Fin r) :
    ∃ h z L Z, Schedule (taskRank (A := A)) j h z L Z := by
  obtain ⟨H,_,_,rev⟩ := (every_cut hr j).mp fork
  exact schedule_of_reversal taskRank taskRank_step j H rev

#print axioms taskRank
#print axioms taskRank_step
#print axioms branch_schedule
end Tasks
