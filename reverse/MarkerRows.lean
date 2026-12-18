import MarkerOrder

/-!
Separate ordered lists for every marker row and direction. A skeleton
fixes all other choices before the independent uniform orderings. Event
times and required remainders can depend on the skeleton. To bound a pair,
only one coordinate needs to have a strict increase in time.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X I Z : Type}

abbrev MarkerDraw (S : I → Finset X) := ∀ i, Fin (S i).card ↪ ↥(S i)

structure MarkerEvent (I X : Type) where
  gate : Prop
  time : I → ℕ
  rest : I → Finset X

def MarkerEvent.hit [DecidableEq X] (A : MarkerEvent I X)
    {S : I → Finset X} (ω : MarkerDraw S) : Prop :=
  A.gate ∧ ∀ i, remaining (ω i) (A.time i) = A.rest i

variable [Fintype I] [DecidableEq I] [DecidableEq X]

/-- Count independent orderings by a uniform average on the dependent
product. The stocks and arbitrary nonnegative weights can vary with z. -/
def markerMass [Fintype Z] (P : Z → ℝ) (S : Z → I → Finset X)
    (H : ∀ z, MarkerDraw (S z) → Prop) : ℝ :=
  ∑ z, P z * mean (fun ω => if H z ω then 1 else 0)

private theorem mean_dep {D : I → Type} [∀ i, Fintype (D i)] (f : ∀ i, D i → ℝ) :
    mean (fun w : ∀ i, D i => ∏ i, f i (w i)) = ∏ i, mean (f i) := by
  simp only [mean,← Fintype.prod_sum f,prod_div_distrib,Fintype.card_pi,Nat.cast_prod]

omit [DecidableEq I] in
private theorem all_indicators (p : I → Prop) [DecidablePred p] :
    (if ∀ i, p i then (1:ℝ) else 0) = ∏ i, if p i then (1:ℝ) else 0 := by
  by_cases h : ∀ i, p i
  · rw [ite_eq_left h]
    exact (prod_eq_one (fun i _ => ite_eq_left (h i))).symm
  rw [ite_eq_right h]
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem marker_rows (S : I → Finset X) (A : MarkerEvent I X)
    (valid : ∀ i, A.time i ≤ (S i).card) :
    mean (fun ω : MarkerDraw S => if A.hit ω then 1 else 0) =
      if A.gate then ∏ i, marker (S i) (A.time i) (A.rest i) else 0 := by
  by_cases gate : A.gate
  · rw [ite_eq_left gate]
    let f (i : I) (e : Fin (S i).card ↪ ↥(S i)) :=
      if remaining e (A.time i) = A.rest i then (1:ℝ) else 0
    trans mean (fun ω : MarkerDraw S => ∏ i, f i (ω i))
    · congr 1
      funext ω
      simp only [MarkerEvent.hit,gate,true_and]
      exact all_indicators (fun i => remaining (ω i) (A.time i) = A.rest i)
    rw [mean_dep f]
    exact prod_congr rfl fun i _ => ordered_marker _ _ (valid i) le_rfl
  simp [mean,MarkerEvent.hit,gate]

omit [Fintype I] [DecidableEq I] in
private theorem one_order (S R T : Finset X) {a b K L : ℕ} (pos : 0 < L)
    (step : a < b) (few : b-a ≤ K) (valid : b ≤ S.card) (stock : L ≤ R.card) :
    mean (fun e : Fin S.card ↪ ↥S =>
      if remaining e a = R ∧ remaining e b = T then 1 else 0) ≤
      ((K:ℝ) / L) * mean (fun e : Fin S.card ↪ ↥S =>
        if remaining e a = R then 1 else 0) := by
  have le := ordered_pair_le S R T (a:=a) (b:=b-a) (by omega) (by omega) few
  rw [Nat.add_sub_of_le step.le] at le
  rw [ordered_marker _ _ (step.le.trans valid) le_rfl,mul_comm]
  exact le.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr pos)
      (Nat.cast_le.mpr stock)) (marker_nonneg _ _ _))

theorem row_pair (S : I → Finset X) (A B : MarkerEvent I X) {K L : ℕ} (pos : 0 < L)
    (witness : (∃ ω : MarkerDraw S, A.hit ω) → B.gate → ∃ i,
      A.time i < B.time i ∧ B.time i - A.time i ≤ K ∧ B.time i ≤ (S i).card ∧
      L ≤ (A.rest i).card) :
    mean (fun ω : MarkerDraw S => if A.hit ω ∧ B.hit ω then 1 else 0) ≤
      ((K:ℝ) / L) * mean (fun ω : MarkerDraw S => if A.hit ω then 1 else 0) := by
  have nn : 0 ≤ ((K:ℝ) / L) * mean (fun ω : MarkerDraw S => if A.hit ω then 1 else 0) :=
    mul_nonneg (by positivity) (mean_nn fun _ => by split <;> simp)
  by_cases joint : ∃ ω : MarkerDraw S, A.hit ω ∧ B.hit ω
  · obtain ⟨ω,hA,hB⟩ := joint
    obtain ⟨j,step,few,valid,stock⟩ := witness ⟨ω,hA⟩ hB.1
    let f (i : I) (e : Fin (S i).card ↪ ↥(S i)) :=
      if remaining e (A.time i) = A.rest i then (1:ℝ) else 0
    let g (i : I) (e : Fin (S i).card ↪ ↥(S i)) :=
      if remaining e (A.time i) = A.rest i ∧ remaining e (B.time i) = B.rest i then (1:ℝ) else 0
    have first (w : MarkerDraw S) : (if A.hit w then (1:ℝ) else 0) = ∏ i, f i (w i) := by
      simp only [MarkerEvent.hit,hA.1,true_and]
      exact all_indicators (fun i => remaining (w i) (A.time i) = A.rest i)
    have both (w : MarkerDraw S) :
        (if A.hit w ∧ B.hit w then (1:ℝ) else 0) = ∏ i, g i (w i) := by
      simp only [MarkerEvent.hit,hA.1,hB.1,true_and,← forall_and]
      exact all_indicators (fun i => remaining (w i) (A.time i) = A.rest i ∧
        remaining (w i) (B.time i) = B.rest i)
    simp only [first,both]
    rw [mean_dep g,mean_dep f]
    calc
      _ ≤ ∏ i, (if i = j then (K:ℝ) / L else 1) * mean (f i) := by
        apply prod_le_prod₀
        · intro i _
          exact mean_nn fun e => by unfold g; split <;> simp
        intro i _
        by_cases h : i = j
        · subst i
          rw [ite_eq_left rfl]
          exact one_order (S j) (A.rest j) (B.rest j) pos step few valid stock
        rw [ite_eq_right h,one_mul]
        apply mean_le
        intro e
        unfold g f
        split
        · rename_i he
          exact le_of_eq (ite_eq_left he.1).symm
        split <;> simp
      _ = _ := by rw [prod_mul_distrib]; simp
  have none (ω : MarkerDraw S) : ¬ (A.hit ω ∧ B.hit ω) := fun h => joint ⟨ω,h⟩
  simpa [mean,none] using nn

/-- A row witnessing the extra draw can depend on all the non-marker
choices. Other rows may move backwards, forwards or stay fixed. -/
theorem simultaneous_pair [Fintype Z] (P : Z → ℝ) (S : Z → I → Finset X)
    (A B : Z → MarkerEvent I X) (nn : ∀ z, 0 ≤ P z) {K L : ℕ} (pos : 0 < L)
    (witness : ∀ z, (∃ ω : MarkerDraw (S z), (A z).hit ω) → (B z).gate → ∃ i,
      (A z).time i < (B z).time i ∧ (B z).time i - (A z).time i ≤ K ∧
      (B z).time i ≤ (S z i).card ∧ L ≤ ((A z).rest i).card) :
    markerMass P S (fun z ω => (A z).hit ω ∧ (B z).hit ω) ≤
      ((K:ℝ) / L) * markerMass P S (fun z ω => (A z).hit ω) := by
  rw [markerMass,markerMass,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [mul_left_comm _ (P z)]
  apply mul_le_mul_of_nonneg_left _ (nn z)
  refine le_trans (le_of_eq ?_) (row_pair (S z) (A z) (B z) pos (witness z))
  congr 1
  funext ω
  by_cases h : (A z).hit ω ∧ (B z).hit ω <;> simp only [h,↓reduceIte]

#print axioms marker_rows
#print axioms row_pair
#print axioms simultaneous_pair
end
end Reversal
