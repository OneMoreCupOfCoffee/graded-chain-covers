import WordTests
import Qualify

/-! The global tests on the target word supply the physical stocks
and the middle-of-window test, uniformly for every available ticket. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section

theorem middle_estimate {b q t w Λ lo hi : ℝ}
    (hb : 0 < b) (hq : 0 < q) (ht : 0 < t) (hw : 0 ≤ w) (hΛ : 0 ≤ Λ)
    (ample : 2*(Λ*t+w) ≤ b/q)
    (low : |lo-b/q| ≤ Λ*t) (high : |hi-b/q| ≤ Λ*t) :
    |2*hi - (lo+hi)| + 2*w ≤ 2*q*(Λ*t+w)/b * (lo+hi) := by
  obtain ⟨a,c⟩ := abs_le.mp low
  obtain ⟨d,e⟩ := abs_le.mp high
  have cnt : b/q ≤ lo+hi := by linarith only [a,d,ample,hw]
  have near : |2*hi-(lo+hi)| ≤ 2*(Λ*t) :=
    abs_le.mpr ⟨by linarith only [d,c],by linarith only [a,e]⟩
  calc
    _ ≤ 2*(Λ*t+w) := by linarith only [near]
    _ = 2*q*(Λ*t+w)/b * (b/q) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left cnt (by positivity)

variable {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X]
  {rank : P → ℕ} {r K L b m w : ℕ} {ℓ : Fin r → ℤ} {A : Deck rank r}
  {B : Space A X β S H K} {z : X → W r P} {T Λ ξ δ t : ℝ}

omit [Fintype X] in
theorem stock_count (s : Finset X) (a : W r P) (z : X → W r P) :
    ∑ i ∈ s, BlockMean.delta a (z i) =
    ((s.filter fun i => z i = a).card:ℝ) - s.card/(Fintype.card (W r P):ℝ) := by
  unfold BlockMean.delta
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div]
  congr 1
  rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : z i = a <;> simp [h]

omit [Fintype X] in
private theorem counts_same (s : Finset X) (p : X → Prop) (a b : DecidablePred p) :
    (@Finset.filter X p a s).card = (@Finset.filter X p b s).card := by
  rw [Subsingleton.elim a b]

variable [Nonempty β] [Nonempty S] [AddCommGroup H] [Fintype β] [Fintype S]

theorem Prepared.word_stock [Nonempty P] (h : B.Prepared b m w ℓ)
    (good : B.globalOK T Λ ξ δ z) (box : B.inBox z) (inj : B.distinctRows z)
    (ht : 0 < t) (square : t^2 = (b:ℝ)) (hΛ : 0 ≤ Λ) (hm : 0 < m)
    (ample : 2*(Λ*t+w) ≤ (b:ℝ)/Fintype.card (W r P))
    (moves : (K:ℝ) ≤ δ*((m:ℝ)/Fintype.card (W r P)))
    (room : (K:ℝ)+L ≤ ((m:ℝ)/Fintype.card (W r P))/2) :
    Nonempty ((B.request z box inj).LocalSize B.experiment B.span L δ
      (2*Fintype.card (W r P)*(Λ*t+w)/(b:ℝ))) := by
  let _ : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  have hq : (0:ℝ) < Fintype.card (W r P) := Nat.cast_pos.mpr Fintype.card_pos
  have hb : (0:ℝ) < b := square ▸ sq_pos_of_pos ht
  have ordinary (i : β) (a : W r P) (D : DecidablePred fun x => z x = a) :
      |((@Finset.filter X (fun x => z x = a) D (B.row i)).card:ℝ) -
        (b:ℝ)/Fintype.card (W r P)| ≤ Λ*t := by
    have p := good.2.1 i a
    rw [score_counts,h.rows,← square,Real.sqrt_sq ht.le,abs_div,abs_of_pos ht,
      div_le_iff₀ ht,square] at p
    exact (counts_same (B.row i) (fun x => z x = a) _ D) ▸ p
  have enough (i : β) (a : W r P) (D : DecidablePred fun x => z x = a) :
      B.span ≤ (@Finset.filter X (fun x => z x = a) D (B.row i)).card := by
    rw [h.width]
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith only [(abs_le.mp (ordinary i a D)).1,ample,
      mul_nonneg hΛ ht.le,Nat.cast_nonneg (α:=ℝ) w]
  have low (i v d) : B.span ≤ ((B.experiment.T i v d).low z).card :=
    enough v (B.experiment.T i v d).lo _
  have high (i v d) : B.span ≤ ((B.experiment.T i v d).high z).card :=
    enough v (B.experiment.T i v d).hi _
  have mid (i v d) :
      |2*(((B.experiment.T i v d).high z).card:ℝ) -
        ((B.experiment.T i v d).active z).card| + 2*B.span ≤
       (2*Fintype.card (W r P)*(Λ*t+w)/(b:ℝ))*((B.experiment.T i v d).active z).card := by
    rw [Piece.Ticket.population,Nat.cast_add,h.width]
    exact middle_estimate hb hq ht (Nat.cast_nonneg w) hΛ ample
      (ordinary v (B.experiment.T i v d).lo _) (ordinary v (B.experiment.T i v d).hi _)
  let u := B.request z box inj
  refine ⟨⟨B.offset_le z,low,high,
    (fun j => mid (j,u.cell j) (u.row j) (u.tag j).1),
    (fun _ => (m:ℝ)/Fintype.card (W r P)),(fun _ => div_pos (Nat.cast_pos.mpr hm) hq),?_,
    (fun _ => moves),(fun _ => room)⟩⟩
  intro j a
  let x := B.experiment.markers.letter j a
  have p := good.2.2.2.2 j x
  rw [stock_count,h.marks,mul_div_assoc] at p
  have eq : (B.experiment.markers.stocks u.target (j,a)).card =
      ((B.mark j).filter (fun i => z i = x)).card :=
    counts_same (B.mark j) (fun i => z i = x) _ _
  change |((B.experiment.markers.stocks u.target (j,a)).card:ℝ) -
      (m:ℝ)/Fintype.card (W r P)| ≤ δ*((m:ℝ)/Fintype.card (W r P))
  rw [eq]
  exact p

#print axioms middle_estimate
#print axioms stock_count
#print axioms Prepared.word_stock
end
end Tickets.Deck.Space
