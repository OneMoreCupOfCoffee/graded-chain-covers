import RealCost

/-!
Every premise concerns finite geometry, counts, or local probabilities.
The conclusion controls a schedule-averaged, normalized forward mass.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X W G M J D S β : Type} [Fintype X] [DecidableEq X] [Fintype W]
  [AddCommGroup G] [Fintype M] [Fintype J] [Fintype D] [Fintype S] [Fintype β]
  [Nonempty D] [Nonempty S] {p q : ℕ}

def price (R : ReverseData W β J D p) (w K q : ℕ) (ρ δ η b : ℝ) :=
  (1-4*δ)^K * (1-2*η)^(w*Fintype.card J) * b^(p+q) *
    Real.exp (R.exponent (R.remainder w ρ))

theorem finite_reversal
    (a : Launch X W G J β (D × S) p q) (g : J ↪ β) (d : J → D × S)
    (e : Ends p q β D S)
    (F : RowMap J β p q → (Slot J p q → D × S) → Frame M J X W p q)
    (R : ReverseData W β J D p) {w K : ℕ} {ρ δ η b : ℝ}
    (rows : Fintype.card J + p + q ≤ Fintype.card β)
    (pos : 0 < a.layer.card)
    (hd : 0 ≤ δ) (sd : δ ≤ 1/4) (he : 0 ≤ η) (se : η ≤ 1/2)
    (hb : 0 ≤ b) (good : e.good b)
    (agreeing : ∀ σ z, assigns g σ → matchesTag d z →
      a.aligned e σ z (F σ z) ∧ (F σ z).fits e σ z ∧
      Nonempty (Sizes (F σ z).toBox w K δ η))
    (avail : R.S = available g)
    (law : R.ShiftLaw w ρ)
    (counts : ∀ j t, ∀ i ∈ R.S, shiftedCounts (e.moved j i) t
      (law.count i (R.src j t)) (law.count i (R.dst j t)) w) :
    a.mass (fun _ _ _ => 1) ≤ 1 ∧
    price R w K q ρ δ η b / a.layer.card ≤ a.mass (designated g d e F) := by
  have nn : 0 ≤ (1-4*δ)^K * (1-2*η)^(w*Fintype.card J) :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨a.normalize rows pos,?_⟩
  unfold price
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (real_price g e R avail law counts)
      (mul_nonneg nn (pow_nonneg hb _))) (Nat.cast_nonneg _)) ?_
  apply a.hit_lower g d e F rows pos hb good nn
  intro σ z h1 h2
  obtain ⟨al,fit,⟨s⟩⟩ := agreeing σ z h1 h2
  exact ⟨al,fit,volume_lower hd sd he se s⟩

#print axioms finite_reversal
end
end Reversal
