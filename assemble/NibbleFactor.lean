import NibbleLoad

/-! Integrate the boosted weights using the exact survival identity.
Only the two individual edges and their union are needed. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ τ : ℝ}

def upper (s : ℕ) (τ κ : ℝ) := exp (-τ + τ * (2 * (s : ℝ))^2 * κ)

private theorem integrate (μ : Finset E → ℝ)
    (hsurv : ∀ A : Finset V, A ⊆ S →
      avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A))
    (A : Finset V) (ha : A ⊆ S) (c z : ℝ) (F : Finset E → ℝ)
    (hf : ∀ X, F X = if A ⊆ left B S X then exp c * z else 0) :
    avg μ F = exp (c + -τ * load B w A) * z := by
  rw [exp_add,← hsurv A ha,avg,avg,mul_sum,sum_mul]
  refine sum_congr rfl fun X _ => ?_
  rw [hf]
  split <;> ring

private theorem control (h : Regular B S w κ) (hk : 0 ≤ κ) (hτ : 0 ≤ τ)
    (A : Finset V) (ha : A ⊆ S) (hs : A.card ≤ 2*s)
    (c d : ℝ) (hc : c ≤ τ * (((A.card : ℝ) - 1) + d)) :
    exp (c + -τ * load B w A) ≤ upper s τ κ * exp (τ*d) := by
  have hpow : (A.card : ℝ)^2 ≤ (2 * (s : ℝ))^2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs) _
  have hbase : (A.card : ℝ) - (2 * (s : ℝ))^2 * κ ≤ load B w A :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hpow hk) _).trans
      (load_bounds B S w h hk A ha).1
  rw [upper,← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hbase hτ]

theorem raw_avg (h : Regular B S w κ) (hk : 0 ≤ κ) (hsize : ∀ i, (B i).card ≤ s)
    (hτ : 0 ≤ τ) (μ : Finset E → ℝ)
    (hsurv : ∀ A : Finset V, A ⊆ S →
      avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A))
    (i : E) :
    exp (-τ) * w i ≤ avg μ (fun X => raw B w τ (left B S X) i) ∧
      avg μ (fun X => raw B w τ (left B S X) i) ≤ upper s τ κ * w i := by
  by_cases hi : w i = 0
  · simp [avg,raw,hi]
  have ha := h.inside i (lt_of_le_of_ne (h.nonneg i) (Ne.symm hi))
  let c := τ * ((B i).card - (1:ℝ))
  rw [integrate B S w μ hsurv (B i) ha c (w i)
    (fun X => raw B w τ (left B S X) i) (fun _ => rfl)]
  constructor
  · refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (h.nonneg i)
    unfold c
    linarith [mul_le_mul_of_nonneg_left (load_bounds B S w h hk (B i) ha).2 hτ]
  · have hh := control B S w h hk hτ (B i) ha (show (B i).card ≤ 2*s by
        have := hsize i; omega) c 0 (by rw [add_zero])
    rw [mul_zero,exp_zero,mul_one] at hh
    exact mul_le_mul_of_nonneg_right hh (h.nonneg i)

theorem raw_prod_avg (h : Regular B S w κ) (hk : 0 ≤ κ) (hsize : ∀ i, (B i).card ≤ s)
    (hτ : 0 ≤ τ) (μ : Finset E → ℝ)
    (hsurv : ∀ A : Finset V, A ⊆ S →
      avg μ (fun X => if A ⊆ left B S X then 1 else 0) = exp (-τ * load B w A))
    (i j : E) (v : V) (hi : v ∈ B i) (hj : v ∈ B j) :
    avg μ (fun X => raw B w τ (left B S X) i * raw B w τ (left B S X) j) ≤
      upper s τ κ * (w i * w j) + upper s τ κ * exp (τ*s) *
        (if v ∈ B i ∧ v ∈ B j ∧ ¬ (B i ∩ B j ⊆ {v}) then w i * w j else 0) := by
  by_cases hi0 : w i = 0
  · simp [avg,raw,hi0]
  by_cases hj0 : w j = 0
  · simp [avg,raw,hj0]
  have ha := union_subset
    (h.inside i (lt_of_le_of_ne (h.nonneg i) (Ne.symm hi0)))
    (h.inside j (lt_of_le_of_ne (h.nonneg j) (Ne.symm hj0)))
  have hw := mul_nonneg (h.nonneg i) (h.nonneg j)
  let c := τ * ((B i).card - (1:ℝ)) + τ * ((B j).card - (1:ℝ))
  have hf (X : Finset E) :
      raw B w τ (left B S X) i * raw B w τ (left B S X) j =
        if B i ∪ B j ⊆ left B S X then exp c * (w i * w j) else 0 := by
    by_cases h₁ : B i ⊆ left B S X
    · by_cases h₂ : B j ⊆ left B S X
      · simp only [raw,h₁,h₂,union_subset_iff,↓reduceIte,and_self,boost,c,exp_add]
        ring
      · simp [raw,union_subset_iff,h₂]
    · simp [raw,union_subset_iff,h₁]
  rw [integrate B S w μ hsurv (B i ∪ B j) ha c (w i * w j) _ hf]
  have hs : (B i ∪ B j).card ≤ 2*s := by
    have := card_union_le (B i) (B j)
    have := hsize i
    have := hsize j
    omega
  have bound (d : ℕ) (hd : (B i ∩ B j).card ≤ d + 1) :
      exp (c + -τ * load B w (B i ∪ B j)) * (w i * w j) ≤
        upper s τ κ * exp (τ*d) * (w i * w j) := by
    refine mul_le_mul_of_nonneg_right (control B S w h hk hτ _ ha hs c d ?_) hw
    have hcard : (B i).card + (B j).card ≤ (B i ∪ B j).card + (d + 1) := by
      have := card_union_add_card_inter (B i) (B j)
      omega
    have hr : ((B i).card : ℝ) + (B j).card ≤ ((B i ∪ B j).card : ℝ) + ((d:ℝ) + 1) := by
      exact_mod_cast hcard
    unfold c
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ
  by_cases he : B i ∩ B j ⊆ {v}
  · have hb := bound 0 (by simpa using card_le_card he)
    simpa [he] using hb
  · rw [ite_eq_left (And.intro hi (And.intro hj he))]
    have hc : (B i ∩ B j).card ≤ s := (card_le_card inter_subset_left).trans (hsize i)
    exact (bound s (by omega)).trans (le_add_of_nonneg_left (mul_nonneg (exp_pos _).le hw))

#print axioms raw_avg
#print axioms raw_prod_avg
end Dasef.Nibble
