import OneSide
import MonotoneFit
import Neighbor
import TaskCriterion

/-!
A single checkpoint, selected in advance, suffices to detect branching.
The witness is a globally increasing yes/no event of the adjacent states
alone. Every minimizing regression assigns the selected rank a negative
coefficient. On a disjoint union of chains, a single distribution over
legal moves gives the coefficient for every real-valued response.
-/
namespace Tasks
open LocalFlags Finset
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A] [Nonempty A] {r : ℕ}

theorem chains_of_blind (hr : 2 ≤ r) (j : Fin r) (d : W r (DownSet A) → ℝ)
    (hd : Dual rank j d) (h : Blind j d) : Chains A := by
  by_cases next : j.val + 1 < r
  · apply chains_of_forks (no_merge_of_blind hd h next)
    apply one_side
    intro s
    exact hd.midpoint_interval h hr step ⊥ s bot_le (fun _ => rfl) (by omega)
  · refine chains_of_forks ?_ (no_split_of_blind hd h (by omega))
    have lower (s : DownSet Aᵒᵈ) :
        (∑ y : Set.Icc (⊥ : DownSet Aᵒᵈ) s,
          (rank (⊥ : DownSet Aᵒᵈ) + rank s - 2 * rank y.val)) = 0 := by
      rw [opposite_sum,hd.midpoint_interval h hr step (restore s) ⊤ le_top
        (by omega) (fun _ => rfl),neg_zero]
    intro x a b ha hb
    exact (one_side (A := Aᵒᵈ) lower (OrderDual.toDual x)
      (OrderDual.toDual a) (OrderDual.toDual b) ha hb).symm

#print axioms chains_of_blind
end Tasks

namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] {r : ℕ}

def near (j k : Fin r) := k.val + 1 = j.val ∨ j.val + 1 = k.val

noncomputable def keep (j : Fin r) (x : Fin r → P) (k : Fin r) := if near j k then x k else ⊥

theorem neighbor_zero (ρ : P → ℝ) (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) :
    (∑ x, offRank ρ j (keep j x.val) * d x) = 0 := by
  unfold offRank
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  by_cases h : near j k
  · simp only [keep,h,ite_true,mul_comm (ρ _) (d _)]
    exact (hd.2.2 k).trans (ite_eq_right (mem_erase.mp hk).1.symm)
  · simp [keep,h,← mul_sum,hd.2.1]

theorem neighbor_joint (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (bad : ¬ Blind j d) :
    ∃ G : (Fin r → P) → Bool, NeighborOnly j (fun x => G x = true) ∧
      Monotone (yes G) ∧ 0 < ∑ x, yes G x.val * d x := by
  obtain ⟨H,only,pos⟩ := hd.neighbor_witness bad
  let f (x : Fin r → P) : ℝ := if H x then 1 else 0
  let h (x : Fin r → P) := f x + offRank ρ j (keep j x)
  have fixed (x y : Fin r → P) (e : ∀ k, near j k → x k = y k) : h x = h y := by
    have ke : keep j x = keep j y := by
      funext k
      unfold keep
      split
      · exact e _ (by assumption)
      · rfl
    unfold h f
    rw [only x y e,ke]
  have mono : Monotone h := by
    intro a b le
    by_cases e : ∀ k, near j k → a k = b k
    · exact (fixed _ _ e).le
    push Not at e
    obtain ⟨k,hk,ne⟩ := e
    have order : keep j a ≤ keep j b := by
      intro i
      simp only [keep]
      split
      · exact le i
      · exact le_rfl
    have gap := offRank_increase ρ step j _ _ order k (by unfold near at hk; omega)
      (by simpa only [keep,hk,ite_true] using ne)
    have one : f a ≤ 1 := by unfold f; split <;> norm_num
    have zero : 0 ≤ f b := by unfold f; split <;> norm_num
    unfold h
    linarith only [gap,one,zero]
  have good : 0 < ∑ x : W r P, h x.val * d x := by
    simp only [h,add_mul,sum_add_distrib,neighbor_zero ρ j d hd,add_zero]
    simpa only [f,mul_comm (d _) _] using pos
  obtain ⟨t,ok⟩ := threshold (fun x => h x.val) d hd.2.1 good
  let G := fun x => decide (t ≤ h x)
  refine ⟨G,?_,?_,?_⟩
  · intro a b e
    simp only [G,fixed a b e]
  · intro a b le
    by_cases ha : t ≤ h a
    · simp [yes,G,ha,ha.trans (mono le)]
    · simp [yes,G,ha]
      split <;> norm_num
  · simpa only [yes,G,decide_eq_true_eq,ite_mul,one_mul,zero_mul] using ok

#print axioms neighbor_zero
#print axioms neighbor_joint
end LocalFlags

namespace Tasks
open LocalFlags
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A] [Nonempty A] {r : ℕ}

theorem every_cut (hr : 2 ≤ r) (j : Fin r) :
    ¬ Chains A ↔ ∃ G : (Fin r → DownSet A) → Bool,
      NeighborOnly j (fun x => G x = true) ∧ Ignores j G ∧ Reverses rank j G := by
  constructor
  · intro fork
    obtain ⟨d,hd,_⟩ := dual_unique (rank (A := A)) step j
    have bad : ¬ Blind j d := fun h => fork (chains_of_blind hr j d hd h)
    obtain ⟨G,only,mon,pos⟩ := neighbor_joint rank step j d hd bad
    refine ⟨G,only,?_,reversal rank step j d hd G mon pos⟩
    intro a b e
    have iff := only.off a b e
    cases ha : G a <;> cases hb : G b <;> first | rfl | simp [ha,hb] at iff
  · rintro ⟨G,_,_,rev⟩ chains
    exact ((sign_iff hr).mpr chains).safe j G rev

theorem average_iff_chains (hr : 2 ≤ r) (j : Fin r) :
    Averages (rank (A := A)) j ↔ Chains A := by
  constructor
  · intro av
    by_contra fail
    obtain ⟨G,_,_,rev⟩ := (every_cut hr j).mp fail
    exact av.safe G rev
  · intro chains
    exact (averages_iff rank step hr).mp ((classification r).mpr chains) j

#print axioms every_cut
#print axioms average_iff_chains
end Tasks
