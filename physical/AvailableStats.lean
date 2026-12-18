import WordTests
import Qualify

/-! Restricting the empirical covariance to the rows left after decoding.
The deleted rows may depend arbitrarily on the observed word. The
estimate charges their actual number, with no independence assumption. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {β : Type} {r : ℕ}

private theorem center_avg {s : Finset β} (hs : 0 < s.card) (f : β → ℝ) (c : ℝ) :
    (s.card:ℝ)*|avg s f - c| = |∑ i ∈ s, (f i - c)| := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← avg_times hs f,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s.card)]

theorem avg_after_removal [Fintype β] (g : Fin r ↪ β) (many : r < Fintype.card β)
    {f : β → ℝ} {c ξ M : ℝ} (base : |avg univ f - c| ≤ ξ)
    (entry : ∀ i, |f i - c| ≤ M) :
    |avg (available g) f - c| ≤ ((Fintype.card β:ℝ)*ξ + r*M)/((Fintype.card β:ℝ)-r) := by
  have all : 0 < (univ : Finset β).card := by rw [card_univ]; omega
  have held : (univ.image g).card = r := by
    rw [card_image_of_injective _ g.injective,card_univ,Fintype.card_fin]
  have rest : (available g).card = Fintype.card β - r := by
    rw [available_card,Fintype.card_fin]
  have pos : 0 < (available g).card := rest.symm ▸ Nat.sub_pos_of_lt many
  have denom : ((available g).card:ℝ) = (Fintype.card β:ℝ)-r := by
    rw [rest,Nat.cast_sub many.le]
  have whole : |∑ i : β, (f i-c)| ≤ (Fintype.card β:ℝ)*ξ := by
    rw [← center_avg all f c,card_univ]
    exact mul_le_mul_of_nonneg_left base (Nat.cast_nonneg _)
  have removed : |∑ i ∈ univ.image g, (f i-c)| ≤ (r:ℝ)*M := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => entry i)).trans ?_)
    rw [sum_const,nsmul_eq_mul,held]
  rw [← denom,le_div_iff₀ (Nat.cast_pos.mpr pos),mul_comm,center_avg pos f c,
    available,sum_sdiff_eq_sub (subset_univ _)]
  exact (abs_sub _ _).trans (add_le_add whole removed)

theorem request_available {X W D S : Type} [Fintype β] {K : ℕ}
    (u : Request X W (Fin r) β D S K) :
    (available u.row).card = Fintype.card β - r := by
  rw [available_card,Fintype.card_fin]

variable {P X S H : Type} [PartialOrder P] [Fintype P]

theorem gammaEntry_unit (x y : W r P) : |gammaEntry (gamma r P) x y| ≤ 1 := by
  have q : (1:ℝ) ≤ Fintype.card (W r P) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (W r P) from ⟨x⟩)
  have n : 0 ≤ gamma r P := by unfold gamma; positivity
  have l : gamma r P ≤ 1 := by
    rw [gamma,div_le_iff₀ (zero_lt_one.trans_le q),one_mul]
    exact q
  rw [gammaEntry,abs_le]
  split <;> constructor <;> nlinarith only [n,l,sq_nonneg (gamma r P)]

variable {rank : P → ℕ} {K b m w : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  {B : Space A X β S H K} {T cap ξ δ t : ℝ} [Fintype X] [Fintype β] [Fintype S]
  [Nonempty β] [Nonempty S] [AddCommGroup H]

omit [Fintype X] [Fintype β] in
theorem Prepared.centered_score (h : B.Prepared b m w ℓ)
    (u : Request X (W r P) (Fin r) β (Fin A.D) S K)
    (ht : 0 < t) (hsq : t^2 = (b:ℝ)) (i : β) (x : W r P) :
    B.centered u t i x = BlockMean.score (B.row i) x u.target := by
  rw [centered,count,score_counts,h.rows,← hsq,Real.sqrt_sq ht.le,sub_div,
    div_right_comm (t^2),sq,mul_div_cancel_right₀ _ ht.ne']

theorem Prepared.available_covariance (h : B.Prepared b m w ℓ)
    (u : Request X (W r P) (Fin r) β (Fin A.D) S K)
    (ht : 0 < t) (hsq : t^2 = (b:ℝ)) (good : B.globalOK T cap ξ δ u.target)
    (many : r < Fintype.card β) (x y : W r P) :
    |avg (available u.row) (fun i => B.centered u t i x * B.centered u t i y) -
      gammaEntry (gamma r P) x y| ≤
      ((Fintype.card β:ℝ)*ξ+(r:ℝ)*(1+cap^2))/((Fintype.card β:ℝ)-r) := by
  simp_rw [h.centered_score u ht hsq]
  apply avg_after_removal u.row many (good.2.2.1 x y)
  intro i
  refine (abs_sub _ _).trans ?_
  rw [add_comm (1:ℝ),sq,abs_mul]
  have dx := good.2.1 i x
  have dy := good.2.1 i y
  exact add_le_add (mul_le_mul dx dy (abs_nonneg _) ((abs_nonneg _).trans dx))
    (gammaEntry_unit x y)

#print axioms avg_after_removal
#print axioms request_available
#print axioms gammaEntry_unit
#print axioms Prepared.centered_score
#print axioms Prepared.available_covariance
end
end Tickets.Deck.Space
