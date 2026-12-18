import ResidualRank
import BoundTarget

/-! The empirical witness for the actual decoded request. Its scale,
cap, covariance tolerance and residual bounds depend on the scalar
parameters alone, uniformly over the passing words. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β J H : Type} [PartialOrder P] [Fintype P] [Nonempty P]
  [Fintype X] [Fintype β] [Nonempty β] [Fintype J] [Nonempty J] [AddCommGroup H]
  {rank : P → ℕ} {r s T d m : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  {B : Space A X β J H (s^128)} {C δ : ℝ} {z : X → W r P}

theorem Prepared.build_empirical (h : B.Prepared ((s^48*d)^2) m (2*T*d) ℓ)
    (hβ : Fintype.card β = s^160)
    (rest : Fintype.card X - s^160*(s^48*d)^2 ≤ (s^48*d)^2)
    (close : ∀ j, |(B.level j:ℝ) - Fintype.card X * mean (observable rank j)| ≤ C)
    (good : B.globalOK T s (1/(s:ℝ)^48) δ z) (box : B.inBox z) (inj : B.distinctRows z)
    (hs : 0 < s) (hd : 0 < d) (large : r < s^160) (enough : 2*(r*s^128) ≤ s^160-r) :
    ∃ E : B.Empirical (B.request z box inj), E.t = ((s^48*d:ℕ):ℝ) ∧ E.cap = (s:ℝ) ∧
      E.tolerance = sampleCap r s ∧ E.τ = residualCap rank r s T d C := by
  let u := B.request z box inj
  let t := ((s^48*d:ℕ):ℝ)
  let _ : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  have ht : 0 < t := by unfold t; positivity
  have ht2 : t^2 = (((s^48*d)^2:ℕ):ℝ) := (Nat.cast_pow _ _).symm
  have small : B.residualSites.card ≤ (s^48*d)^2 := by
    rw [h.residual_card,hβ]
    exact rest
  have avail : (available u.row).card = s^160-r := by rw [request_available,hβ]
  have many : r < Fintype.card β := hβ.symm ▸ large
  have passed : B.globalOK T s (1/(s:ℝ)^48) δ u.target := good
  let E : B.Empirical u := {
    t := t
    ht := ht
    size := fun i => by rw [h.rows,ht2]
    hq := Nat.cast_pos.mpr Fintype.card_pos
    hS := by rw [avail]; exact Nat.sub_pos_of_lt large
    hp := by rw [avail]; exact (Nat.mul_le_mul_left 2 (moved_bound u)).trans enough
    cap := s
    hcap := Nat.cast_nonneg s
    tolerance := sampleCap r s
    τ := residualCap rank r s T d C
    ranks := by
      intro a
      have v := h.residual_rank ht ht2 box inj good (Nat.cast_nonneg s) small close a
      dsimp only at v
      rw [h.width] at v
      exact v
    bounded := fun i _ x => by
      rw [h.centered_score u ht ht2]
      exact passed.2.1 i x
    covariance := by
      intro x y
      have v := h.available_covariance u ht ht2 passed many x y
      rw [hβ] at v
      exact v
  }
  exact ⟨E,rfl,rfl,rfl,rfl⟩

#print axioms Prepared.build_empirical
end
end Tickets.Deck.Space
