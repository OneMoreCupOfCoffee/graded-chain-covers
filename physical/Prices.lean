import AlignAnchor
import ReadMass
import Allowance
import Visible

/-! A target is eligible by local counts and signed moves in the given
experiment. Neither the event probability nor any compatibility between
two different targets is an input. -/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W J β D S H : Type} {K : ℕ} [AddCommGroup H]
  [Fintype X] [Fintype W] [Fintype J] [Fintype H] [Fintype β] [Fintype D] [Fintype S]
  [Nonempty D] [Nonempty S]
namespace Request
variable (u : Request X W J β D S K) (a : Experiment X W (J → ℤ × H) J β D S H K)

structure Cost (span : ℕ) (ℓ : J → ℤ) (L : ℕ) (budget : ℝ) where
  legal : u.legal a
  price : u.priced a span ℓ
  steps : ℕ
  ρ : ℝ
  δ : ℝ
  η : ℝ
  hd : 0 ≤ δ
  sd : δ ≤ 1/4
  he : 0 ≤ η
  se : η ≤ 1/2
  data : ReverseData W β J D u.L.p
  avail : data.S = available u.row
  law : data.ShiftLaw span ρ
  counts : ∀ j t, ∀ i ∈ data.S, shiftedCounts ((u.view a).ends.moved j i) t
    (law.count i (data.src j t)) (law.count i (data.dst j t)) span
  sizes : ∀ σ w, assigns u.row σ → matchesTag u.tag w →
    Sizes (u.frame a σ w).toBox span steps δ η
  large : ∀ σ w hr ht m, (K:ℝ)+L ≤ (sizes σ w hr ht).scale m / 2
  allowance : Allowance data span steps u.L.q a.plan.layer.card ρ δ η
    (1-1/(Fintype.card S:ℝ)) budget

variable {u a} {span L : ℕ} {ℓ : J → ℤ} {budget : ℝ}

theorem Cost.marginal (c : u.Cost a span ℓ L budget) (rank : a.Ranked span ℓ)
    (balanced : a.table.Balanced)
    (slots : Fintype.card J * (2*K) ≤ Fintype.card β) (pos : 0 < a.plan.layer.card) :
    1/budget ≤ markerMass a.plan.weight (Screen.stock a.markers)
      (fun z ω => (u.test a z).hit ω) := by
  rw [u.exact_mass a c.legal slots pos]
  have hb : 0 ≤ 1-1/(Fintype.card S:ℝ) :=
    sub_nonneg.mpr (div_le_self (by norm_num) (by exact_mod_cast Fintype.card_pos (α:=S)))
  have rows := (Plan.count u.L.order).le.trans (Layout.slots.le.trans slots)
  refine (c.allowance.paid pos c.sd c.se hb).trans ?_
  exact (finite_reversal (a.plan.launch u.L.order) u.row u.tag (u.view a).ends
    (u.frame a) c.data rows pos c.hd c.sd c.he c.se hb (u.endpoint a balanced)
    (fun σ w hr ht => ⟨u.aligned a σ w rank c.legal c.price hr ht,
      (u.ordinary a c.legal hr ht).compatible,⟨c.sizes σ w hr ht⟩⟩)
    c.avail c.law c.counts).2

#print axioms Cost.marginal
end Request
end
end Reversal
