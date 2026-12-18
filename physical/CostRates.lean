import GrowthLimit
import BoundTarget

/-! Power bounds for the rank residuals and the actual reverse log
and Taylor errors. A negative second exponent is used before d
is chosen. Everything remaining is uniform in the word. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous PowerRate
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P]

private theorem castRate {f : Idx → ℝ} {a b c d : ℤ}
    (h : Growth f a b) (ha : a = c) (hb : b = d) : Growth f c d := by
  rwa [← ha,← hb]

theorem residual_rate (rank : P → ℕ) (r T : ℕ) (C : ℝ) (j : Fin r) :
    Growth (fun i => residualCap rank r i.1 T i.2 C j) 1 0 := by
  have small : Growth (fun i => (C+((i.1^128:ℕ):ℝ))/((i.1^48*i.2:ℕ):ℝ)) 80 (-1) :=
    castRate ((((Growth.const C).raiseTo 128 (by decide)).add PowerRate.slots).over
      (g:=fun i => ((i.1^48*i.2:ℕ):ℝ)) inv_row) (by decide) (by decide)
  have mid : Growth (fun i => ((2*T*i.2:ℕ):ℝ)/((i.1^48*i.2:ℕ):ℝ)) (-48) 0 :=
    castRate ((PowerRate.width T).over (g:=fun i => ((i.1^48*i.2:ℕ):ℝ)) inv_row)
      (by decide) (by decide)
  have high : Growth (fun i => (i.1:ℝ)*((r:ℝ)+1)*(∑ x : W r P, |rankF rank j x|)) 1 0 :=
    castRate ((PowerRate.first.mul (Growth.const ((r:ℝ)+1))).mul
      (Growth.const (∑ x : W r P, |rankF rank j x|))) (by decide) (by decide)
  simpa only [residualCap,add_div] using ((small.collapse 1).add (mid.raiseTo 1 (by decide))).add high

variable {w : Idx → ℕ} {ρ θ : Idx → ℝ}

theorem stock_rate (γ : ℝ)
    (hw : Growth (fun i => (w i:ℝ)) 0 1) (hp : Growth ρ (-48) (-1)) :
    Growth (fun i => stockError (w i) (ρ i) γ i.1) (-47) (-1) := by
  have l : Growth (fun i => ρ i * i.1) (-47) (-1) :=
    castRate (hp.mul PowerRate.first) (by decide) (by decide)
  have r : Growth (fun i => (ρ i)^2 * γ * w i) (-96) (-1) :=
    castRate (((hp.pow 2).mul (Growth.const γ)).mul hw) (by decide) (by decide)
  exact l.add (r.raiseTo (-47) (by decide))

theorem log_rate (γ : ℝ)
    (hw : Growth (fun i => (w i:ℝ)) 0 1) (hp : Growth ρ (-48) (-1)) :
    Growth (fun i => logError (w i) (ρ i) γ i.1) (-141) 0 := by
  have h : Growth (fun i => logError (w i) (ρ i) γ i.1) (-94) (-1) :=
    castRate (((Growth.const 4).mul hw).mul ((stock_rate γ hw hp).pow 2)) (by decide) (by decide)
  exact h.collapse (-141)

theorem exp_rates {d g G : Idx → ℝ}
    (hd : Growth d (-47) 0) (hg : Growth g (-96) 0) (hG : Growth G (-141) 0) :
    Growth (fun i => d i + g i + G i) (-47) 0 ∧
    Growth (fun i => expError (d i) (g i) (G i)) (-141) 0 := by
  have tot := (hd.add (hg.raiseTo (-47) (by decide))).add (hG.raiseTo (-47) (by decide))
  have two : Growth (fun i => 2*d i) (-47) 0 :=
    castRate ((Growth.const 2).mul hd) (by decide) (by decide)
  have tail := hg.add (hG.raiseTo (-96) (by decide))
  have last := (two.add (hg.raiseTo (-47) (by decide))).add (hG.raiseTo (-47) (by decide))
  have cube : Growth (fun i => (d i + g i + G i)^3) (-141) 0 :=
    castRate (tot.pow 3) (by decide) (by decide)
  exact ⟨tot,(cube.add hG).add (((tail.mul last).div_const 2).raiseTo (-141) (by decide))⟩

#print axioms residual_rate
#print axioms stock_rate
#print axioms log_rate
#print axioms exp_rates
end
end Tickets.Deck.Space
