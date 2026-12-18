import Regression
import NoSplit

/-!
A binary outcome may depend on all observations except cut j.
If all such outcomes have zero pairing with the rank dual, the
conditional mean rank at j is the midpoint of the allowed interval.
This uses only zero context sums, with no sign assumption on a flow.
A branching prerequisite forces a binary outcome with a strictly
negative projected slope, even though changing j cannot change it.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} {r : ℕ}

/-- The predicate ignores j even on tuples outside the weak flags. -/
def ConstantOff (j : Fin r) (H : (Fin r → P) → Prop) : Prop :=
  ∀ x y, (∀ k, k ≠ j → x k = y k) → (H x ↔ H y)

variable [PartialOrder P] [Fintype P] {j : Fin r} {ρ : P → ℝ} {d : W r P → ℝ}

def Blind (j : Fin r) (d : W r P → ℝ) : Prop :=
  ∀ H : (Fin r → P) → Prop, ConstantOff j H →
    (∑ x, d x * (if H x.val then 1 else 0)) = 0

theorem Blind.zero_fiber (h : Blind j d) (x : W r P) :
    (∑ y : W r P with Same j x y, d y) = 0 := by
  let H (y : Fin r → P) := ∀ k, k ≠ j → x.val k = y k
  have fixed : ConstantOff j H := by
    intro y z e
    exact ⟨fun u k hk => (u k hk).trans (e k hk),
           fun v k hk => (v k hk).trans (e k hk).symm⟩
  rw [← h H fixed,sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases hy : H y.val
  · rw [ite_eq_left (show Same j x y from hy),ite_eq_left hy,mul_one]
  · rw [ite_eq_right (show ¬ Same j x y from hy),ite_eq_right hy,mul_zero]

theorem Dual.witness (hd : Dual ρ j d) (bad : ¬ Blind j d) :
    ∃ H : (Fin r → P) → Prop, ConstantOff j H ∧
      0 < ∑ x, d x * (if H x.val then 1 else 0) := by
  unfold Blind at bad
  obtain ⟨H,ne⟩ := not_forall.mp bad
  obtain ⟨fixed,ne⟩ := not_imp.mp ne
  rcases lt_or_gt_of_ne ne with neg | pos
  · let C (x : Fin r → P) := ¬H x
    refine ⟨C, fun x y h => not_congr (fixed x y h),?_⟩
    calc
      _ < 0 - ∑ x, d x * (if H x.val then 1 else 0) := sub_pos.mpr neg
      _ = _ := by
        nth_rw 1 [← hd.2.1]
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hx : H x.val <;> simp [C,hx]
  · exact ⟨H,fixed,pos⟩

theorem Dual.energy (hd : Dual ρ j d) : 0 < ∑ x, d x ^ 2 := by
  have neq : ∃ x, d x ≠ 0 := by
    by_contra! all
    have h := hd.2.2 j
    simp [all] at h
  obtain ⟨x,hx⟩ := neq
  exact sum_pos' (fun y _ => sq_nonneg (d y)) ⟨x,mem_univ x,sq_pos_of_ne_zero hx⟩

theorem Dual.change (hd : Dual ρ j d) (x y : W r P) (h : Same j x y) :
    d y - d x = -(∑ z, d z ^ 2) * (ρ (y.val j) - ρ (x.val j)) := by
  obtain ⟨a,b,eq⟩ := hd.1
  have slope : (∑ z, d z ^ 2) = -b j := by
    calc
      _ = ∑ z, (a + ∑ i, b i * ρ (z.val i)) * d z :=
        sum_congr rfl fun x _ => by rw [← eq,sq]
      _ = _ := by rw [affine_pair]; simp [hd.2.1,hd.2.2,mul_ite]
  rw [slope,neg_neg]
  exact change_one a b eq j x y h

variable [BoundedOrder P] [Nontrivial P]

theorem Dual.formula_of_blind (hd : Dual ρ j d) (blind : Blind j d) (hr : 2 ≤ r)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) :
    d = fun x => ((∑ z, d z ^ 2)/2) * D ρ j x := by
  let c := (∑ z, d z ^ 2)/2
  let f (x : W r P) := d x + (-c)*D ρ j x
  have af : Affine ρ f := hd.1.add ((affine_D ρ j).scale (-c))
  have vanish (x : W r P) (hs : Short j x) : f x = 0 := by
    let S := univ.filter (fun y => Same j x y)
    have same (y : W r P) (hy : y ∈ S) : f y = f x := by
      have h := (mem_filter.mp hy).2
      obtain ⟨l,u⟩ := same_bounds j x y h
      have e := hd.change x y h
      unfold f D c
      rw [l,u]
      linarith only [e]
    have z : (∑ y ∈ S, f y) = 0 := by
      unfold f S
      rw [sum_add_distrib,← mul_sum,blind.zero_fiber,short_total j x hs ρ]
      ring
    rw [sum_congr rfl same,sum_const,nsmul_eq_mul] at z
    have pos : 0 < S.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
    exact (mul_eq_zero.mp z).resolve_left (by positivity)
  funext x
  have eq := rigid hr j step af vanish x
  unfold f c at eq
  linarith only [eq]

theorem Dual.midpoint (hd : Dual ρ j d) (blind : Blind j d) (hr : 2 ≤ r)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (x : W r P) :
    (∑ t : Set.Icc (left j x) (right j x),
      (ρ (left j x) + ρ (right j x) - 2 * ρ t.val)) = 0 := by
  have z := blind.zero_fiber x
  rw [hd.formula_of_blind blind hr step,← mul_sum,fiber_sum] at z
  simp only [place_D] at z
  exact (mul_eq_zero.mp z).resolve_left (by have := hd.energy; positivity)

theorem Dual.midpoint_interval (hd : Dual ρ j d) (blind : Blind j d) (hr : 2 ≤ r)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (a b : P) (hab : a ≤ b)
    (ha : j.val = 0 → a = ⊥) (hb : j.val + 1 = r → b = ⊤) :
    (∑ t : Set.Icc a b, (ρ a + ρ b - 2 * ρ t.val)) = 0 := by
  let x := splitWord r a b hab j.val
  have l : left j x = a := by
    unfold left
    split
    · simp only [x,splitWord,ite_eq_left (show j.val - 1 < j.val by omega)]
    · exact (ha (by omega)).symm
  have u : right j x = b := by
    unfold right
    split
    · simp only [x,splitWord,ite_eq_right (show ¬ j.val+1 < j.val by omega)]
    · exact (hb (by omega)).symm
  have z := hd.midpoint blind hr step x
  rw [l,u] at z
  exact z

#print axioms Dual.midpoint_interval
#print axioms Blind.zero_fiber
#print axioms Dual.witness
#print axioms Dual.energy
#print axioms Dual.change
#print axioms Dual.formula_of_blind
#print axioms Dual.midpoint
end LocalFlags

namespace Tasks
open LocalFlags
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A] [Nonempty A] {r : ℕ}
  {j : Fin r} {d : W r (DownSet A) → ℝ}

/-- Every nonfinal cut can expose a merge. -/
theorem no_merge_of_blind (hd : Dual rank j d) (blind : Blind j d) (next : j.val + 1 < r)
    (x a b : A) (ha : a ≤ x) (hb : b ≤ x) : a ≤ b ∨ b ≤ a := by
  apply no_merge_of_sum _ x a b ha hb
  intro s
  exact hd.midpoint_interval blind (by omega) step ⊥ s bot_le (fun _ => rfl) (by omega)

/-- Every noninitial cut can expose a split. -/
theorem no_split_of_blind (hd : Dual rank j d) (blind : Blind j d) (prev : 0 < j.val)
    (x a b : A) (ha : x ≤ a) (hb : x ≤ b) : a ≤ b ∨ b ≤ a := by
  apply no_split_of_sum _ x a b ha hb
  intro s
  exact hd.midpoint_interval blind (by omega) step s ⊤ le_top (by omega) (fun _ => rfl)

#print axioms no_merge_of_blind
#print axioms no_split_of_blind
end Tasks
