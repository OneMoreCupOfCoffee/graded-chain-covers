import Empirical
import DeckDecode

/-! A local numerical test on a single word. No order, probability,
pairwise separation or common library is an input. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K) (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

variable [Fintype X] [Fintype β] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]

def budget (e : ℝ) : ℝ := (1+e)*B.experiment.plan.layer.card

structure Control (L : ℕ) (e : ℝ) where
  E : B.Empirical u
  δ : ℝ
  η : ℝ
  hd : 0 ≤ δ
  sd : δ ≤ 1/4
  he : 0 ≤ η
  se : η ≤ 1/2
  localCounts : u.LocalSize B.experiment B.span L δ η
  logs : stockError B.span (rho r P E.t) E.data.γ E.cap ≤ 1/2
  expansion : 2*E.data.θ*E.cap + E.data.θ^2*E.data.γ +
    logError B.span (rho r P E.t) E.data.γ E.cap ≤ 1
  entries : entryCap E.data.γ E.data.θ E.cap (E.data.remainder B.span (rho r P E.t)) ≤ 1/4
  markers : ((r*K:ℕ):ℝ)*(4*δ) ≤ e/8
  active : ((B.span*r:ℕ):ℝ)*(2*η) ≤ e/8
  seeds : ((u.L.p+u.L.q:ℕ):ℝ)*(1-(1-1/(Fintype.card S:ℝ))) ≤ e/8
  injection : -(E.data.exponent (E.data.remainder B.span (rho r P E.t))) ≤ e/8

variable {u B} {e : ℝ} {L : ℕ} (c : B.Control u L e)

def Control.law : c.E.data.ShiftLaw B.span (rho r P c.E.t) where
  count := B.count u.target
  hr := c.E.scale_pos.le
  unit := mul_pos (pow_pos c.E.scale_pos _) (one_div_pos.mpr c.E.hq)
  scale := rfl
  center := fun i _ x => B.normalized_row u _ c.E.ht i x c.E.hq
  stock := fun j d i _ => B.source_stock u c.localCounts j d i
  log_small := c.logs
  exp_small := c.expansion
  cap_small := c.entries

def Control.cost (c : B.Control u L e)
    (ranked : B.experiment.Ranked B.span B.level) (price : u.priced B.experiment B.span B.level)
    (he : 0 ≤ e) (le : e ≤ 1) :
    u.Cost B.experiment B.span B.level L (B.budget e) where
  legal := c.localCounts.legal ranked
  price := price
  steps := Fintype.card (Fin r)*K
  ρ := rho r P c.E.t
  δ := c.δ
  η := c.η
  hd := c.hd
  sd := c.sd
  he := c.he
  se := c.se
  data := c.E.data
  avail := rfl
  law := c.law
  counts := B.counts u c.E.data c.law rfl rfl rfl
  sizes := c.localCounts.sizes ranked
  large := c.localCounts.large ranked
  allowance := by
    rw [Fintype.card_fin]
    exact ⟨e,he,le,le_rfl,c.markers,by simpa only [Fintype.card_fin] using c.active,c.seeds,c.injection⟩

def qualifies (B : Space A X β S H K) (L : ℕ) (e : ℝ) (y : X → W r P) : Prop :=
  ∃ box : B.inBox y, ∃ inj : B.distinctRows y,
    Nonempty (B.Control (B.request y box inj) L e)

#print axioms Control.law
#print axioms Control.cost
#print axioms qualifies
end
end Tickets.Deck.Space
