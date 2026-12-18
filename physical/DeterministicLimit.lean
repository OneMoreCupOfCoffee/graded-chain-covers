import CostRates
import FeeRate
import SampleRate
import BuildControl

/-! Choose the large scale before the rounding threshold. All
higher-order errors are uniform over the requests. The multiplier
in the row size may be taken arbitrarily large at the last step. -/
namespace Tickets.Deck.Space
open Filter Finset LocalFlags Reversal Simultaneous PowerRate
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}

private theorem reindex {f : Idx → ℝ} {a b c d : ℤ}
    (h : Growth f a b) (ha : a = c) (hb : b = d) : Growth f c d := by
  rwa [← ha,← hb]

set_option maxHeartbeats 750000 in
theorem scalar_bounds (A : Deck rank r) (T : ℕ) (C : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ScalarBound A s T d C e := by
  let γ := gamma r P
  let ρ (i : Idx) := rho r P ((i.1^48*i.2:ℕ):ℝ)
  let w (i : Idx) := 2*T*i.2
  let θ (i : Idx) := (w i:ℝ) * ρ i
  let rem (i : Idx) := expError (2*θ i*i.1) ((θ i)^2*γ) (logError (w i) (ρ i) γ i.1)
  have hw : Growth (fun i => (w i:ℝ)) 0 1 := PowerRate.width T
  have hp : Growth ρ (-48) (-1) :=
    reindex ((Growth.const (Fintype.card (W r P):ℝ)).over
      (g:=fun i => ((i.1^48*i.2:ℕ):ℝ)) inv_row) (by decide) (by decide)
  have ht : Growth θ (-48) 0 := reindex (hw.mul hp) (by decide) (by decide)
  have hd : Growth (fun i => 2*θ i*i.1) (-47) 0 :=
    reindex (((Growth.const 2).mul ht).mul PowerRate.first) (by decide) (by decide)
  have hg : Growth (fun i => (θ i)^2*γ) (-96) 0 :=
    reindex ((ht.pow 2).mul (Growth.const γ)) (by decide) (by decide)
  obtain ⟨up,tail⟩ := exp_rates hd hg (log_rate γ hw hp)
  have hr : Growth rem (-141) 0 := tail
  have total := fee_rate A γ (fun i => i.1^128) (fun i => i.1^160-r) θ
    (fun i => i.1) (fun i => sampleCap r i.1) rem
    (fun i => residualCap rank r i.1 T i.2 C)
    PowerRate.slots (available_rate r) ht PowerRate.first (sample_rate r) hr
    (residual_rate rank r T C)
  have h1 := ((stock_rate γ hw hp).collapse (-1)).small (by decide)
    (show (0:ℝ)<1/2 by norm_num)
  have h2 := up.small (by decide) (show (0:ℝ)<1 by norm_num)
  have h3 := (entry_rate γ ht PowerRate.first hr).small (by decide)
    (show (0:ℝ)<1/4 by norm_num)
  have h4 := total.small (by decide) (show 0 < e/8 by positivity)
  change ∀ᶠ i : Idx in PowerRate.large, ScalarBound A i.1 T i.2 C e
  filter_upwards [available_large r,h1,h2,h3,h4] with i h a b c d
  exact ⟨h.1,h.2,a,b,c,d⟩

theorem all_controls [Nonempty P] (hr : 2 ≤ r) (A : Deck rank r) : deterministic A := by
  let : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  intro e C he _ hc T ht
  have basic := elementary_choices r (Fintype.card (W r P)) T (by omega)
    Fintype.card_pos ht he
  filter_upwards [basic,scalar_bounds A T C he,eventually_gt_atTop (0:ℕ)] with s choose cost hs
  intro κ hk
  obtain ⟨L,S,δ,hl,hS,hδ,small,next⟩ := choose κ hk
  refine ⟨L,S,δ,hl,hS,hδ,small,?_⟩
  filter_upwards [next] with m mh
  filter_upwards [mh,cost] with d elm bound
  exact sound_of_bounds hs hc elm bound

#print axioms scalar_bounds
#print axioms all_controls
end
end Tickets.Deck.Space
