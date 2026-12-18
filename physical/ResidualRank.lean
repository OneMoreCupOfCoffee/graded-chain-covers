import ResidualScore
import AvailableStats

/-! Arbitrarily deleting the current rows affects each rank by at
most the sum of r bounded row projections. The residual sites cost
at most one further projection when their cardinality is at most the
row width. Neither the removal law nor a conditional limit is needed. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X] [Fintype β]
  {rank : P → ℕ} {r K b m w : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  {B : Space A X β S H K} {T cap ξ δ t C : ℝ}

theorem row_rank_partition (B : Space A X β S H K) (z : X → W r P) (a : Fin r) :
    rankError rank univ z a = (∑ i, rankError rank (B.row i) z a) +
      rankError rank B.residualSites z a := by
  have e : rankError rank (B.rowSites univ) z a = ∑ i, rankError rank (B.row i) z a := by
    unfold rankError rowSites
    rw [sum_biUnion (fun i _ j _ ne => B.apart i j ne)]
  rw [← e]
  unfold rankError residualSites
  rw [sum_sdiff_eq_sub (subset_univ _)]
  ring

variable [Fintype S] [Nonempty β] [Nonempty S] [AddCommGroup H]

theorem Prepared.deleted_rank (h : B.Prepared b m w ℓ) (ht : 0 < t) (ht2 : t^2 = (b:ℝ))
    {z : X → W r P} (good : B.globalOK T cap ξ δ z)
    (small : B.residualSites.card ≤ b) (g : Fin r ↪ β) (a : Fin r) :
    |(∑ i ∈ available g, rankError rank (B.row i) z a) - rankError rank univ z a| ≤
      t * (cap * ((r:ℝ)+1) * (∑ x, |rankF rank a x|)) := by
  let d := t * (cap * (∑ x, |rankF rank a x|))
  have each (s : Finset X) (size : s.card ≤ b)
      (bounded : ∀ x, |BlockMean.score s x z| ≤ cap) : |rankError rank s z a| ≤ d := by
    have le : Real.sqrt (s.card:ℝ) ≤ t := by
      have k := Real.sqrt_le_sqrt (Nat.cast_le.mpr size : (s.card:ℝ) ≤ b)
      rwa [← ht2,Real.sqrt_sq ht.le] at k
    rw [← rank_project,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul le (projection_cap _ _ bounded) (abs_nonneg _) ht.le
  have deleted : |∑ i ∈ univ.image g, rankError rank (B.row i) z a| ≤ (r:ℝ)*d := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine (sum_le_sum fun i _ => each (B.row i) (h.rows i).le (good.2.1 i)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_image_of_injective _ g.injective,card_univ,Fintype.card_fin]
  have extra := each B.residualSites small good.2.2.2.1
  rw [available,sum_sdiff_eq_sub (subset_univ _),B.row_rank_partition z a]
  rw [show (∑ i, rankError rank (B.row i) z a) -
        (∑ i ∈ univ.image g, rankError rank (B.row i) z a) -
        ((∑ i, rankError rank (B.row i) z a) + rankError rank B.residualSites z a) =
        -((∑ i ∈ univ.image g, rankError rank (B.row i) z a) +
          rankError rank B.residualSites z a) by ring,abs_neg]
  exact (abs_add_le _ _).trans ((add_le_add deleted extra).trans_eq (by unfold d; ring))

theorem Prepared.residual_rank [Nonempty P] (h : B.Prepared b m w ℓ)
    (ht : 0 < t) (ht2 : t^2 = (b:ℝ)) {z : X → W r P}
    (box : B.inBox z) (inj : B.distinctRows z) (good : B.globalOK T cap ξ δ z)
    (_hcap : 0 ≤ cap) (small : B.residualSites.card ≤ b)
    (close : ∀ j, |(B.level j:ℝ) - Fintype.card X * mean (observable rank j)| ≤ C)
    (a : Fin r) :
    let u := B.request z box inj
    |(∑ i ∈ available u.row, proj (rankF rank a) (B.centered u t i)) -
      gamma r P * B.theta t * crossings u a| ≤
      (C + K + B.span)/t + cap * ((r:ℝ)+1)*(∑ x : W r P, |rankF rank a x|) := by
  intro u
  have site (i : β) :
      t * proj (rankF rank a) (B.centered u t i) = rankError rank (B.row i) z a := by
    have eq : B.centered u t i = fun x => BlockMean.score (B.row i) x z :=
      funext (h.centered_score u ht ht2 i)
    rw [eq,← rank_project,h.rows,← ht2,Real.sqrt_sq ht.le]
  have scale : t * (gamma r P * B.theta t * crossings u a) = B.span * crossings u a := by
    let _ : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
    have hq : (0:ℝ) < Fintype.card (W r P) := Nat.cast_pos.mpr Fintype.card_pos
    unfold gamma theta rho
    field_simp
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [← abs_of_nonneg ht.le,← abs_mul,abs_of_nonneg ht.le,mul_sub,mul_sum]
  simp_rw [site,scale]
  rw [mul_add,mul_div_cancel₀ _ ht.ne',add_comm]
  exact (abs_sub_le _ (rankError rank univ z a) _).trans
    (add_le_add (h.deleted_rank ht ht2 good small u.row a) (B.rank_crossing box inj close a))

#print axioms row_rank_partition
#print axioms Prepared.deleted_rank
#print axioms Prepared.residual_rank
end
end Tickets.Deck.Space
