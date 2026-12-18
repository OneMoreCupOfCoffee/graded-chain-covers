import Question

namespace Review
open Tickets.Deck Tickets.Deck.Space Reversal
open scoped Classical

theorem provision : fromIntervals := by
  intro P _ _ _ _ r rank step hr test
  exact grid_of_tests rank step hr test

theorem recurrence : finiteBound := by
  intro r K ε pos
  obtain ⟨κ,hκ,rounds⟩ := Dasef.Nibble.rounding ((2*K)^r) ε pos
  refine ⟨κ,hκ,?_⟩
  intro P X β S H _ _ _ _ _ _ _ _ _ rank A B L b m w ℓ e
    h he le slots hl small strict y word
  exact ⟨h.cover rounds he le pos slots hl small strict y word,
    h.recur rounds he le pos slots hl small strict y word,
    RowSalt.fraction_le Fintype.card_pos r,h.rest_size⟩

theorem charge : exactBox := by
  intro X P _ _ _ r R h
  exact R.exact_fee h

theorem convergence : sufficient := by
  intro P _ _ _ r rank A strict est
  apply Tickets.Deck.Space.limit rank strict
  intro e he le
  obtain ⟨K,large⟩ := est e he le
  obtain ⟨κ,pos,rounds⟩ := Dasef.Nibble.rounding ((2*K)^r) e he
  obtain ⟨N,next⟩ := large κ pos
  refine ⟨N,?_⟩
  intro X _ n
  obtain ⟨B,h,slots,hl,small,order,y,word,marked,lower,bound,cheap⟩ := next X n
  obtain ⟨peakpos,less,ineq⟩ := h.contract rounds he le slots hl small order y word
    marked lower bound (fun π => localize (cheap π))
  exact ⟨peakpos,B.Rest,inferInstance,less,ineq⟩

#print axioms provision
#print axioms recurrence
#print axioms charge
#print axioms convergence
end Review
