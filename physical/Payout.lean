import Screen
/-! Pay for a single ordinary draw. The selected peaks account for the
whole ordinary product. The same marker permutations are used at every visit. -/
namespace Reversal.Screen
open Finset
open scoped Classical
noncomputable section
variable {I X W M G J β D S : Type} {p q : ℕ}
  (t : Screen I X W M J β D S p q)
  (a : Plan I X W G J β (D × S) (Finset X)) (R : Stock.Region M X W)
  [Fintype J] [Fintype M] [Fintype X] [Fintype W] [AddCommGroup G]
  [Fintype I] [Fintype β] [Fintype D] [Fintype S] [Nonempty D] [Nonempty S]
variable (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W)

def payAt (c : Slot J p q → Finset X) : ℝ :=
  (a.launch t.order).scale *
    pay a.weight (stock R) (t.event a R) (Plan.rename t.order (σ,w,y,c))

variable (c : Slot J p q → Finset X)
omit [Nonempty D] [Nonempty S] in
theorem zero_pay
    (bad : ¬ (t.accepts a σ w y ∧ ∀ i, c i ∈ t.choices a σ w y i)) :
    t.payAt a R σ w y c = 0 := by
  have no : ¬(t.event a R (Plan.rename t.order (σ,w,y,c))).gate :=
    fun hg => bad (t.gate a R σ w y hg)
  simp [payAt,pay,MarkerEvent.hit,no,mean]

theorem full_pay (good : t.Fits a R) (slots : Fintype.card I ≤ Fintype.card β)
    (pos : 0 < a.layer.card) (h : t.accepts a σ w y)
    (inset : ∀ i, c i ∈ t.choices a σ w y i) :
    t.payAt a R σ w y c =
      markers (t.frame σ w) y * ∏ i, (1:ℝ) / (a.rack t.order σ w y i).card := by
  have x := good.regular σ w y h
  have legal (i) := x.subset i (inset i)
  have seen := t.observe a R σ w y good c h inset
  rw [payAt,pay,← mul_assoc,a.scaled t.order slots pos σ w y c h.1 h.2.1 legal,
    exact_marker _ _ _ _ h.2.2.2.2 _ _ seen,mul_comm]

theorem precise (good : t.Fits a R) (slots : Fintype.card I ≤ Fintype.card β)
    (pos : 0 < a.layer.card) (h : t.accepts a σ w y) :
    t.payAt a R σ w y c =
      markers (t.frame σ w) y *
        ∏ i, if c i ∈ t.choices a σ w y i then (1:ℝ) / (a.rack t.order σ w y i).card
             else 0 := by
  by_cases ok : ∀ i, c i ∈ t.choices a σ w y i
  · simp only [ok,ite_true]
    exact t.full_pay a R σ w y c good slots pos h ok
  rw [zero_pay _ _ _ _ _ _ _ (fun e => ok e.2)]
  obtain ⟨i,hi⟩ := not_forall.mp ok
  rw [prod_eq_zero (mem_univ i) (ite_eq_right hi),mul_zero]

#print axioms zero_pay
#print axioms full_pay
#print axioms precise
end
end Reversal.Screen
