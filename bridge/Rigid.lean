import LocalFlags
import Mathlib.Order.Atoms.Finite

/-!
A rank-affine function is determined by contexts for which the
available interval is a singleton or has height one. The two saturated
pairs next to bottom and top suffice for every coordinate.
-/
namespace LocalFlags
open Finset
variable {P : Type} [PartialOrder P] {r : ℕ} {ρ : P → ℝ} {d g : W r P → ℝ}

theorem Affine.add (hd : Affine ρ d) (hg : Affine ρ g) :
    Affine ρ (fun x => d x + g x) := by
  obtain ⟨a,b,h⟩ := hd
  obtain ⟨c,e,t⟩ := hg
  exact ⟨a+c,fun i => b i + e i, fun x => by
    simp only [h,t,add_mul,sum_add_distrib]; ring⟩

theorem Affine.scale (hd : Affine ρ d) (c : ℝ) : Affine ρ (fun x => c * d x) := by
  obtain ⟨a,b,h⟩ := hd
  exact ⟨c*a,fun i => c * b i,fun x => by simp only [h,mul_add,mul_sum,mul_assoc]⟩

theorem Affine.constant (c : ℝ) : Affine ρ (fun _ : W r P => c) :=
  ⟨c, fun _ => 0, fun x => by simp⟩

theorem Affine.entry (i : Fin r) : Affine ρ (fun x => ρ (x.val i)) :=
  ⟨0, fun k => if k = i then 1 else 0, fun x => by simp⟩

theorem change_one (a : ℝ) (b : Fin r → ℝ)
    (h : ∀ x, d x = a + ∑ i, b i * ρ (x.val i)) (i : Fin r)
    (x y : W r P) (hxy : Same i x y) :
    d y - d x = b i * (ρ (y.val i) - ρ (x.val i)) := by
  rw [h,h,add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single i,mul_sub]
  · intro k _ hk
    rw [hxy k hk,sub_self]
  · simp

def splitWord (r : ℕ) (u v : P) (huv : u ≤ v) (k : ℕ) : W r P :=
  ⟨fun i => if i.val < k then u else v, by
    intro i j hij
    simp only
    split <;> split <;> first | exact le_rfl | exact huv | omega⟩

variable [BoundedOrder P]

def Short (j : Fin r) (x : W r P) : Prop :=
  left j x = right j x ∨ left j x ⋖ right j x

theorem affine_D (ρ : P → ℝ) (j : Fin r) : Affine ρ (D ρ j) := by
  have l : Affine ρ (fun x => ρ (left j x)) := by
    unfold left
    by_cases h : 0 < j.val
    · simp only [dite_eq_left h]; exact Affine.entry _
    · simp only [dite_eq_right h]; exact Affine.constant _
  have u : Affine ρ (fun x => ρ (right j x)) := by
    unfold right
    by_cases h : j.val+1 < r
    · simp only [dite_eq_left h]; exact Affine.entry _
    · simp only [dite_eq_right h]; exact Affine.constant _
  change Affine ρ (fun x => D ρ j x)
  simpa only [D,sub_eq_add_neg,neg_mul] using
    ((l.add u).add ((Affine.entry j).scale (-2)))

theorem short_step (hr : 2 ≤ r) (j i : Fin r) (a : P) (ha : a ⋖ ⊤)
    (b : P) (hb : ⊥ ⋖ b) :
    ∃ x y : W r P, Short j x ∧ Short j y ∧ Same i x y ∧ x.val i ⋖ y.val i := by
  have pair (u v : P) (h : u ⋖ v) (s : ∀ k : ℕ, i.val ≤ k → k ≤ i.val+1 →
        Short j (splitWord r u v h.le k)) :
      ∃ x y : W r P, Short j x ∧ Short j y ∧ Same i x y ∧ x.val i ⋖ y.val i := by
    refine ⟨_,_,s (i.val+1) (by omega) le_rfl,s i.val le_rfl (by omega),?_,?_⟩
    · intro t ht
      simp only [splitWord]
      split <;> split <;> first | rfl | omega
    · simpa [splitWord] using h
  by_cases l : 0 < j.val ∧ i ≤ j
  · apply pair a ⊤ ha
    intro k _ hk
    have e : right j (splitWord r a ⊤ ha.le k) = ⊤ := by
      unfold right; split
      · simp only [splitWord,ite_eq_right (show ¬ j.val+1 < k by omega)]
      · rfl
    unfold Short
    rw [e,left,dite_eq_left l.1]
    simp only [splitWord]
    split
    · exact Or.inr ha
    · exact Or.inl rfl
  · apply pair ⊥ b hb
    intro k hk _
    have e : left j (splitWord r ⊥ b hb.le k) = ⊥ := by
      unfold left; split
      · simp only [splitWord,ite_eq_left (show j.val-1 < k by omega)]
      · rfl
    unfold Short
    rw [e,right,dite_eq_left (show j.val+1 < r by omega)]
    simp only [splitWord]
    split
    · exact Or.inl rfl
    · exact Or.inr hb

theorem rigid [Fintype P] [Nontrivial P] (hr : 2 ≤ r) (j : Fin r)
    (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (hd : Affine ρ d)
    (vanish : ∀ x, Short j x → d x = 0) : ∀ x, d x = 0 := by
  obtain ⟨a,_,ha⟩ := exists_le_covBy_of_lt (bot_lt_top : (⊥ : P) < ⊤)
  obtain ⟨b,hb,_⟩ := exists_covBy_le_of_lt (bot_lt_top : (⊥ : P) < ⊤)
  obtain ⟨c,u,eq⟩ := hd
  have zero (i : Fin r) : u i = 0 := by
    obtain ⟨x,y,s,t,xy,h⟩ := short_step hr j i a ha b hb
    have v := change_one c u eq i x y xy
    rw [step _ _ h,vanish x s,vanish y t] at v
    simpa using v.symm
  obtain ⟨x,_,s,_⟩ := short_step hr j j a ha b hb
  intro y
  rw [← vanish x s,eq,eq]
  simp [zero]

#print axioms change_one
#print axioms affine_D
#print axioms short_step
#print axioms rigid
end LocalFlags
