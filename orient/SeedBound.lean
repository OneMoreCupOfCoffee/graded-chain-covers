import EndpointMass

/-!
Ordinary-row interface for seeded endpoint tables.
The input is an integer multiplicity statement for the requested
endpoint. The bound used by the reversal proof is a consequence.
-/

namespace Reversal.Endpoint
open Finset
noncomputable section

variable {D S : Type} [Fintype S]

/-- For each ticket, a seed samples one of C pieces uniformly.
The total hit count over seeds attains at least the rounded-down
average multiplicity at the observed rank. -/
def balanced (e : Endpoint D S) : Prop :=
  ∀ d, e.seen d ≤ e.size d ∧
    ∃ (C : ℕ) (hits : S → ℕ),
      (e.size d).choose (e.seen d) ≤ C ∧
      (∀ s, e.prob d s = (hits s : ℝ) / C) ∧
      Fintype.card S * C / (e.size d).choose (e.seen d) ≤ ∑ s, hits s

theorem regular_of_balanced [Nonempty S] (e : Endpoint D S) (h : e.balanced) :
    e.regular (1 - 1 / (Fintype.card S : ℝ)) := by
  intro d
  obtain ⟨hs, C, hits, hC, hp, hf⟩ := h d
  refine ⟨hs, ?_⟩
  let N := (e.size d).choose (e.seen d)
  let k := Fintype.card S
  have hn : 0 < N := Nat.choose_pos hs
  have hc : (0 : ℝ) < C := by exact_mod_cast hn.trans_le hC
  have hk : (0 : ℝ) < k := by exact_mod_cast (Fintype.card_pos (α := S))
  have upper : k * C ≤ C + N * (∑ s, hits s) := by
    refine (Nat.mod_add_div (k*C) N).symm.le.trans ?_
    exact Nat.add_le_add ((Nat.mod_lt _ hn).le.trans hC) (Nat.mul_le_mul_left N hf)
  have real_upper : (k : ℝ) * C ≤ C + (N : ℝ) * ∑ s, (hits s : ℝ) := by
    exact_mod_cast upper
  change 1 - 1 / (k : ℝ) ≤ (N : ℝ) * ((∑ s, e.prob d s) / k)
  simp only [hp, ← sum_div]
  field_simp
  linarith only [real_upper]

#print axioms regular_of_balanced
end
end Reversal.Endpoint

