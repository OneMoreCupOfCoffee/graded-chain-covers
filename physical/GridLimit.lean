import GridWitness
import ScaleTheorem
import CenterWord
import BillLimit

/-! All concentration estimates have been proved on the unrestricted
alphabet. Only a deterministic control bound on passing words is used. -/
namespace Review
open Finset LocalFlags Reversal Tickets Tickets.Deck Tickets.Deck.Space Filter
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
    {rank : P → ℕ} {r : ℕ} {A : Deck rank r}

theorem typical_of_control (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (strict : StrictMono rank) (hr : 2 ≤ r) (ready : deterministic A) : typical A := by
  obtain ⟨C,hc,U,anchor⟩ := central_word strict r
  intro e he he' a ha
  obtain ⟨T,ht,small⟩ := bills_small rank r ha
  obtain ⟨s,⟨⟨few,allow⟩,control⟩,big⟩ :=
    ((small.and (ready e C he he' hc T ht)).and (eventually_ge_atTop (12+2*r))).exists
  have many := row_room (r:=r) (s:=s) (by omega) (by omega)
  have hs : 0 < s := by omega
  refine ⟨s^128,fun κ hk => ?_⟩
  obtain ⟨L,S,δ,hL,hS,hδ,ratio,choice⟩ := control κ hk
  let h := s^160 * (A.D*S)
  obtain ⟨m,⟨bill,sound⟩,hm⟩ :=
    (((allow h δ hδ).and choice).and (eventually_gt_atTop 0)).exists
  obtain ⟨d₀,for_d⟩ := eventually_atTop.1 sound
  obtain ⟨M,layout⟩ := square_layout (s^160) (s^48) (r*h*m) d₀ many.1 (by positivity)
  obtain ⟨V,hV⟩ := eventually_atTop.1 (eventually_word_span C ht)
  refine ⟨U+M+V+1,?_⟩
  intro X _ large
  obtain ⟨d,ge,hd,space,rest,fill,tiny⟩ := layout (Fintype.card X) (by omega)
  obtain ⟨ℓ,y,inc,word,center⟩ := anchor X (by omega)
  exact witness step (by omega) ht (by omega) (by omega) hm hd hS hL hδ ratio few bill
    (for_d d ge) X (by omega) space rest fill tiny (hV _ (by omega)) ℓ y inc word center

theorem ratio_of_control (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (strict : StrictMono rank) (hr : 2 ≤ r) (ready : deterministic A) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      0 < peak rank r X ∧ (peak rank r X : ℝ) ≤ History.minimum r (X → P) ∧
      (History.minimum r (X → P) : ℝ) ≤ allCost P X r ∧
      (allCost P X r : ℝ) ≤ (1+ε)*peak rank r X :=
  sharp_of_typical strict hr (typical_of_control step strict hr ready)

#print axioms typical_of_control
#print axioms ratio_of_control
end
end Review
