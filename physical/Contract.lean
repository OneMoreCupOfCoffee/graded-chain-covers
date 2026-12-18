import UniformCost

/-! A condition expressed in counts and finite rectangles. There is
no assumption on the cost of a library in this or a smaller power. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords Dasef.Joint
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K L b m w : ℕ} {A : Deck rank r}
  [Fintype X] [Fintype β] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B : Space A X β S H K} {ℓ : Fin r → ℤ} {ε e κ : ℝ}

def factor (_B : Space A X β S H K) (m : ℕ) : ℝ :=
  RowSalt.fraction (Fintype.card β) r * (Fintype.card (W r P):ℝ)^(r*Fintype.card H*m)

def inexpensive (B : Space A X β S H K) (L : ℕ) (e : ℝ) : Prop :=
  ∃ boxes : Finset (Rectangle X P r),
    (∀ z, B.leftover L e z → ∃ R ∈ boxes, R.inside z) ∧
    ((∑ R ∈ boxes, R.fee : ℕ):ℝ) ≤ e * peak rank r X

omit [Fintype H] in
theorem Prepared.pay (h : B.Prepared b m w ℓ) (cheap : B.inexpensive L e) :
    (amount (B.leftover L e):ℝ) ≤ e * peak rank r X := by
  obtain ⟨boxes,hit,fees⟩ := cheap
  exact le_trans (Nat.cast_le.mpr
    (envelope h.ordered (Classical.arbitrary S) (B.leftover L e) boxes hit)) fees

theorem Prepared.contract (h : B.Prepared b m w ℓ) (rounds : Rounds ((2*K)^r) e κ)
    (he : 0 < e) (le : e ≤ 1/2)
    (slots : r*(2*K) ≤ Fintype.card β) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (strict : StrictMono B.level) (y : X → W r P)
    (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j)
    (marked : 0 < r*Fintype.card H*m) (lower : 0 < peak rank r B.Rest)
    (bound : B.factor m * peak rank r B.Rest ≤ e * peak rank r X)
    (cheap : ∀ π : Fin r → Equiv.Perm β, (B.relabel π).inexpensive L e) :
    0 < peak rank r X ∧ Fintype.card B.Rest < Fintype.card X ∧
      ratio rank r X ≤ 1+4*e+e*ratio rank r B.Rest := by
  obtain ⟨π,prepared,leq⟩ := h.recur rounds he.le (by linarith : e ≤ 1) he
    slots hl small strict y word
  have cost := prepared.pay (cheap π)
  obtain ⟨pos,hi⟩ := B.anchor strict y word
  have hp : 0 < peak rank r X := pos.trans_le hi
  have np : (0:ℝ) < peak rank r X := Nat.cast_pos.mpr hp
  have nz : (0:ℝ) < peak rank r B.Rest := Nat.cast_pos.mpr lower
  have nn : 0 ≤ ratio rank r B.Rest := div_nonneg (Nat.cast_nonneg _) nz.le
  have d : B.surcharge m ≤ e * peak rank r X * ratio rank r B.Rest := by
    apply le_trans _ (mul_le_mul_of_nonneg_right bound nn)
    rw [mul_assoc,ratio,mul_div_cancel₀ _ nz.ne']
    exact le_rfl
  have dom : (1+e)*(1+e) ≤ 1+3*e := by nlinarith
  refine ⟨hp,?_,(div_le_iff₀ np).mpr (leq.trans ?_)⟩
  · have eq := Fintype.card_congr B.splitSites
    rw [Fintype.card_sum,h.marked_size] at eq
    omega
  apply le_trans (add_le_add (add_le_add (le_refl _) d) cost)
  change (1+e)*((1+e)*(peak rank r X:ℝ)) + _ + _ ≤ _
  nlinarith only [mul_le_mul_of_nonneg_right dom np.le]

#print axioms Prepared.pay
#print axioms Prepared.contract
end
end Tickets.Deck.Space
