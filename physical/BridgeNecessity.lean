import BridgeReversed
import Scale
import TaskCriterion
import BridgeAllSchedules
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
Failure of a required interval test forces a strictly positive,
dimension-independent relative gap for all sufficiently large powers.
The denominator is the largest layer of strict flags. The lower
bound applies even to fractional covers. No distributional estimates
or unproved layer hypotheses appear in the final statement.
-/
namespace History
open Types LocalFlags Finset Filter
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r n K t Z L : ℕ}
    {rank : P → ℕ} {j : Fin r} {z : W r P → ℤ} {h : (Fin r → P) → ℝ}

def Gap (rank : P → ℕ) (r : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    0 < largest r (totalRank n rank) ∧
    (1+ε)*(largest r (totalRank n rank) : ℝ) ≤ relaxed r (Fin n → P) ∧
    relaxed r (Fin n → P) ≤ minimum r (Fin n → P)

def PairGap (rank : P → ℕ) (j : Fin r) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    0 < largest r (totalRank n rank) ∧
    (1+ε)*(largest r (totalRank n rank) : ℝ) ≤ twoWidth (totalRank n rank) j

theorem PairGap.gap (p : PairGap rank j) : Gap rank r := by
  obtain ⟨ε,he,N,cert⟩ := p
  exact ⟨ε,he,N,fun n hn => ⟨(cert n hn).1, (cert n hn).2.trans (two_le_relaxed _ _), relaxed_le⟩⟩

theorem gap_blocks (g : Gap rank r) :
    ¬ Tendsto (fun n => (minimum r (Fin n → P) : ℝ) / largest r (totalRank n rank))
      atTop (nhds 1) := by
  rintro lim
  obtain ⟨ε,he,N,hN⟩ := g
  obtain ⟨n,large,close⟩ := ((eventually_ge_atTop N).and
    (lim.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith)))).exists
  obtain ⟨pos,low,up⟩ := hN n large
  exact close.not_ge ((le_div_iff₀ (by exact_mod_cast pos :
    0 < (largest r (totalRank n rank) : ℝ))).mpr (low.trans up))

variable [BoundedOrder P] [Nontrivial P]
local notation "q" => (Fintype.card (W r P) : ℝ)
local notation "R" => ranks rank r

theorem shifted_bound
    (b : Budget q Z K t ((n:ℝ)/q)) (big : n ≤ 4*K^4*t^2)
    (sch : Schedule rank j h z L Z) (hr : StrictMono rank) :
    (1+price q K/8)*(largest r (totalRank n rank) : ℝ) ≤ twoWidth (totalRank n rank) j := by
  obtain ⟨u,peak,dominates,pos⟩ := peak n r hr
  let M := ∑ c ∈ Shell.layer R n u, (mass c:ℝ)
  let G := ∑ c ∈ Shell.shell R n u K t, (mass c:ℝ)
  obtain ⟨p,p1,_,tail,cost⟩ := b.prices
  have hK : 0 < K := by exact_mod_cast (show 0 < (K:ℝ) by linarith only [b.k1])
  have ht : 0 < t := by exact_mod_cast (show 0 < (t:ℝ) by linarith only [b.t1])
  have good : (1-charge q Z K)*M ≤ G :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left tail 1) pos.le).trans
      (Shell.shell_bound R n u K t hK ht big peak)
  have ne : (Shell.shell R n u K t).Nonempty := by
    have positive : 0 < G := (mul_pos (by linarith only [p1,cost]) pos).trans_le good
    by_contra none
    simp [G,not_nonempty_iff_eq_empty.mp none] at positive
  obtain ⟨s,v,tr⟩ := Shell.transport j b ne sch.bound sch.zero sch.moment sch.fixed
  exact (mul_le_mul_of_nonneg_left dominates (show 0 ≤ 1+price q K/8 by linarith only [p])).trans
    (b.combine pos.le good (transfer_cost b sch hr ne tr))

theorem pairs_of_schedule (sch : Schedule rank j h z L Z) (hr : StrictMono rank) :
    PairGap rank j := by
  have pos : 0 < Fintype.card (W r P) :=
    Fintype.card_pos_iff.mpr ⟨⟨fun _ => ⊥, monotone_const⟩⟩
  obtain ⟨K,N,hK,scale⟩ := scales _ _ pos sch.zpos
  refine ⟨price q K / 8, by unfold price; positivity, max N r,?_⟩
  intro n hn
  obtain ⟨t,_,big,b⟩ := scale n ((le_max_left _ _).trans hn)
  exact ⟨largest_pos (by omega) rank,shifted_bound b big sch hr⟩

omit [BoundedOrder P] [Nontrivial P] in
theorem rank_strict (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) : StrictMono rank := by
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  apply (strictMono_iff_forall_covBy rank).mpr
  intro x y xy
  rw [step _ _ xy]
  exact Nat.lt_succ_self _

theorem two_profiles (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) (hr : 2 ≤ r)
    (fail : ¬ Tests (fun x => (rank x : ℝ)) r) : ∃ j : Fin r, PairGap rank j := by
  obtain ⟨j,_,_,_,_,sch⟩ := schedule rank step hr fail
  exact ⟨j,pairs_of_schedule sch (rank_strict rank step)⟩

theorem obstruction (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) (hr : 2 ≤ r)
    (fail : ¬ Tests (fun x => (rank x : ℝ)) r) : Gap rank r := by
  obtain ⟨_,p⟩ := two_profiles rank step hr fail
  exact p.gap

theorem necessary (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) (hr : 2 ≤ r)
    (lim : Tendsto (fun n => (minimum r (Fin n → P) : ℝ) / largest r (totalRank n rank))
      atTop (nhds 1)) : Tests (fun x => (rank x : ℝ)) r := by
  by_contra fail
  exact gap_blocks (obstruction rank step hr fail) lim

#print axioms gap_blocks
#print axioms shifted_bound
#print axioms PairGap.gap
#print axioms pairs_of_schedule
#print axioms rank_strict
#print axioms two_profiles
#print axioms obstruction
#print axioms necessary
end History

namespace Tasks
open LocalFlags History Finset
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A] [Nonempty A] {r : ℕ}

theorem branching_pairs (hr : 2 ≤ r) (fork : ¬ Chains A) (j : Fin r) :
    PairGap (taskRank (A := A)) j := by
  obtain ⟨_,_,_,_,sch⟩ := branch_schedule hr fork j
  exact pairs_of_schedule sch (rank_strict taskRank taskRank_step)

theorem branching_gap (hr : 2 ≤ r) (fork : ¬ Chains A) :
    Gap (taskRank (A := A)) r :=
  (branching_pairs hr fork ⟨0,by omega⟩).gap

#print axioms branching_pairs
#print axioms branching_gap
end Tasks
