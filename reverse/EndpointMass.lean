import TagLaw

/-!
During reversal the count of starting subsets multiplies the probability
of the *observed* endpoint. An untouched row has equal counts, even if
the starting and sampled sets are different.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {D S : Type} [Fintype D] [Fintype S]

structure Endpoint (D S : Type) where
  size : D → ℕ
  start : D → ℕ
  seen : D → ℕ
  prob : D → S → ℝ
  nn : ∀ d s, 0 ≤ prob d s

namespace Endpoint
def mass (e : Endpoint D S) (w : D × S) : ℝ :=
  ((e.size w.1).choose (e.start w.1):ℝ) * e.prob w.1 w.2

def ratio (e : Endpoint D S) (d : D) : ℝ :=
  ((e.size d).choose (e.start d):ℝ) / (e.size d).choose (e.seen d)

def regular (e : Endpoint D S) (b : ℝ) : Prop :=
  ∀ d, e.seen d ≤ e.size d ∧ b ≤ ((e.size d).choose (e.seen d):ℝ) * mean (e.prob d)

def idle (e : Endpoint D S) : Prop := ∀ d, e.start d = e.seen d

omit [Fintype D] [Fintype S] in
theorem mass_nn (e : Endpoint D S) (w : D × S) : 0 ≤ e.mass w :=
  mul_nonneg (Nat.cast_nonneg _) (e.nn w.1 w.2)

omit [Fintype D] [Fintype S] in
theorem ratio_nn (e : Endpoint D S) (d : D) : 0 ≤ e.ratio d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem seed_mean (e : Endpoint D S) {b : ℝ} (h : e.regular b) :
    b * mean e.ratio ≤ mean e.mass := by
  have eq := mean_pair (fun d s => ((e.size d).choose (e.start d):ℝ) * e.prob d s)
  unfold mass
  rw [eq,← mean_scale]
  apply mean_le
  intro d
  rw [mean_scale]
  have pos : 0 < ((e.size d).choose (e.seen d):ℝ) := by
    exact_mod_cast Nat.choose_pos (h d).1
  rw [ratio,← mul_div_assoc, div_le_iff₀ pos]
  have le := mul_le_mul_of_nonneg_left (h d).2
    (Nat.cast_nonneg ((e.size d).choose (e.start d)) : (0:ℝ) ≤ _)
  linarith only [le]

theorem idle_mean [Nonempty D] (e : Endpoint D S) {b : ℝ}
    (h : e.regular b) (hi : e.idle) : b ≤ mean e.mass := by
  have eq : e.ratio = fun _ => 1 := by
    funext d
    rw [ratio,hi d,div_self]
    exact ne_of_gt (by exact_mod_cast Nat.choose_pos (h d).1)
  simpa only [eq,mean_const,mul_one] using e.seed_mean h

#print axioms mass_nn
#print axioms ratio_nn
#print axioms seed_mean
#print axioms idle_mean
end Endpoint

variable {J β : Type} [Fintype J] {p q : ℕ}

/-- All rows other than the current ones. The slots with unequal
starting and observed sizes are placed first. -/
structure Ends (p q : ℕ) (β D S : Type) where
  moved : Fin p → β → Endpoint D S
  kept : Fin q → β → Endpoint D S

namespace Ends
def good (e : Ends p q β D S) (b : ℝ) : Prop :=
  (∀ j i, (e.moved j i).regular b) ∧
  (∀ j i, (e.kept j i).regular b ∧ (e.kept j i).idle)

def z (e : Ends p q β D S) (j : Fin p) (i : β) : ℝ := mean (e.moved j i).ratio - 1

def factor (e : Ends p q β D S) (σ : RowMap J β p q) (w : Slot J p q → D × S) : ℝ :=
  tailWeight (fun j => (e.moved j (σ (.inr (.inl j)))).mass)
    (fun j => (e.kept j (σ (.inr (.inr j)))).mass) w

def product (e : Ends p q β D S) (i : Fin p → β) : ℝ := ∏ j, (1 + e.z j (i j))

omit [Fintype S] in
theorem product_nn (e : Ends p q β D S) (i : Fin p → β) : 0 ≤ e.product i := by
  apply prod_nonneg
  intro j _
  rw [z,add_sub_cancel]
  exact mean_nn (e.moved j (i j)).ratio_nn

theorem tag_bound [Nonempty D] (e : Ends p q β D S) (d : J → D × S)
    (σ : RowMap J β p q) {b : ℝ} (hb : 0 ≤ b) (h : e.good b) :
    tagMass J (D × S) * (b^(p+q) * e.product (fun i => σ (.inr (.inl i)))) ≤
      mean (fun w => if (∀ j, w (.inl j) = d j) then e.factor σ w else 0) := by
  unfold factor
  refine le_trans ?_ (le_of_eq (reveal_tags d (fun j : Fin p => (e.moved j (σ (.inr (.inl j)))).mass)
    (fun j : Fin q => (e.kept j (σ (.inr (.inr j)))).mass)).symm)
  have tm : 0 ≤ tagMass J (D × S) := by unfold tagMass; positivity
  apply mul_le_mul_of_nonneg_left _ tm
  let t (j : Fin p) := e.moved j (σ (.inr (.inl j)))
  let u (j : Fin q) := e.kept j (σ (.inr (.inr j)))
  have eq : b^(p+q) * e.product (fun i => σ (.inr (.inl i))) =
      (∏ j, b * mean (t j).ratio) * (∏ _ : Fin q, b) := by
    simp only [t,product,z,add_sub_cancel,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,pow_add]
    ring
  rw [eq]
  exact mul_le_mul (prod_le_prod₀ (fun j _ =>
    mul_nonneg hb (mean_nn (t j).ratio_nn)) (fun j _ => (t j).seed_mean (h.1 _ _)))
    (prod_le_prod₀ (fun _ _ => hb) (fun j _ =>
      (u j).idle_mean (h.2 _ _).1 (h.2 _ _).2)) (prod_nonneg fun _ _ => hb)
    (prod_nonneg fun j _ => mean_nn (t j).mass_nn)

#print axioms product_nn
#print axioms tag_bound
end Ends
end
end Reversal
