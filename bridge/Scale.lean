import ShiftBudget

/-!
Choose K once for the given alphabet and integer translation. For
large n the integer scale t = floor(sqrt(floor(n / K^4))) gives a
two-sided bound on n and meets every hypothesis in the budget.
-/
namespace Types

theorem scales (q Z : ℕ) (hq : 0 < q) (hz : 0 < Z) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n : ℕ, N ≤ n → ∃ t : ℕ, 0 < t ∧
      n ≤ 4*K^4*t^2 ∧ Budget q Z K t ((n : ℝ)/q) := by
  let K := 256*q^3*Z^2
  let L := 338*q*K^2
  have hk : 0 < K := by unfold K; positivity
  have hl : 0 < L := by unfold L; positivity
  have hk4 : 0 < K^4 := by positivity
  refine ⟨K,K^4*L^2,hk,?_⟩
  intro n hn
  let t := Nat.sqrt (n / K^4)
  have big : L ≤ t := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hk4, ← sq, Nat.mul_comm]
    exact hn
  have ht := hl.trans_le big
  have low : K^4*t^2 ≤ n := by
    rw [Nat.mul_comm, ← Nat.le_div_iff_mul_le hk4]
    exact Nat.sqrt_le' _
  have high : n ≤ 4*K^4*t^2 := by
    calc
      _ ≤ (t+1)^2*K^4 := ((Nat.div_lt_iff_lt_mul hk4).mp (Nat.lt_succ_sqrt' _)).le
      _ ≤ (2*t)^2*K^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  refine ⟨t,ht,high,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact_mod_cast (Nat.succ_le_of_lt hq)
  · exact_mod_cast (Nat.succ_le_of_lt hz)
  · exact_mod_cast (Nat.succ_le_of_lt hk)
  · exact_mod_cast (Nat.succ_le_of_lt ht)
  · exact_mod_cast (show 256*q^3*Z^2 ≤ K from le_rfl)
  · exact_mod_cast (show 338*q*K^2 ≤ t from big)
  · rw [mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0)]
    exact_mod_cast low

#print axioms scales
end Types
