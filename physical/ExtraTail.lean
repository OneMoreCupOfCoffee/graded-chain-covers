import FreezePrice
import WordTests
import BlockTail
import UnionTail
import RankTail

/-! The residual sites include every marker and also the unused
remainder. The marker tests need no independence from the residual. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal BlockMean
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X] [Fintype β]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}

def extraBill (q r h m : ℕ) (L δ : ℝ) : ℝ :=
  (q:ℝ) * (2*Real.exp 1 / Real.exp L) + ((r:ℝ)*h)*(q*((q:ℝ)^2/(m*δ^2)))

theorem rare_of_prob [Nonempty P] (p : (X → W r P) → Prop) {a : ℝ}
    (hp : prob p ≤ a) : rare (univ.filter p) a := by
  let : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  unfold prob at hp
  have h := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp hp
  rw [Fintype.card_fun,Nat.cast_pow] at h
  exact h

theorem extra_tail [Fintype H] [Nonempty P] (B : Space A X β S H K) {m : ℕ}
    (hm : 0 < m) (hs : 0 < B.residualSites.card) (marks : ∀ i, (B.mark i).card = m)
    {L δ : ℝ} (hd : 0 < δ) :
    prob (fun y => ¬ B.extraOK L δ y) ≤
      extraBill (Fintype.card (W r P)) r (Fintype.card H) m L δ := by
  let : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  let f (a : W r P) (y : X → W r P) := L < |BlockMean.score B.residualSites a y|
  let g (j : Fin r × H) (a : W r P) (y : X → W r P) :=
    δ * ((B.mark j).card:ℝ)/Fintype.card (W r P) < |∑ i ∈ B.mark j, delta a (y i)|
  have fail (y : X → W r P) (bad : ¬ B.extraOK L δ y) :
      (∃ a, f a y) ∨ (∃ j a, g j a y) := by
    by_contra! no
    exact bad ⟨fun a => le_of_not_gt (no.1 a),fun j a => le_of_not_gt (no.2 j a)⟩
  refine le_trans (prob_mono fail) ((prob_or _ _).trans (add_le_add ?_ ?_))
  · refine (prob_exists f).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun a _ => cap_tail B.residualSites hs a L)
  · let v := (Fintype.card (W r P):ℝ)^2/((m:ℝ)*δ^2)
    have one (j : Fin r × H) : prob (fun y => ∃ a, g j a y) ≤
        (Fintype.card (W r P):ℝ)*v := by
      refine (prob_exists (g j)).trans ?_
      have le (a : W r P) : prob (g j a) ≤ v := by
        have h := marker_tail (B.mark j) (by rw [marks]; exact hm) a hd
        exact h.trans_eq (by rw [marks])
      simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun a _ => le a)
    refine (prob_exists (fun j y => ∃ a, g j a y)).trans ?_
    simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
      using sum_le_sum (s:=univ) (fun j _ => one j)

#print axioms rare_of_prob
#print axioms extra_tail
end
end Tickets.Deck.Space
