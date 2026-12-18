import Threshold

/-!
The ranks outside cut j have zero pairing with the dual for j.
Their sum grows by at least one when any of those coordinates rises,
enough to offset the largest possible loss of a binary response.
Thresholding then gives a monotone event on the entire product.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} {r : ℕ}

def Ignores (j : Fin r) (H : (Fin r → P) → Bool) : Prop :=
  ∀ a b, (∀ k, k ≠ j → a k = b k) → H a = H b

noncomputable def offRank (ρ : P → ℝ) (j : Fin r) (a : Fin r → P) : ℝ :=
  ∑ k ∈ univ.erase j, ρ (a k)

theorem offRank_eq (ρ : P → ℝ) (j : Fin r) (a b : Fin r → P)
    (same : ∀ k, k ≠ j → a k = b k) : offRank ρ j a = offRank ρ j b :=
  sum_congr rfl fun k hk => congrArg ρ (same k (mem_erase.mp hk).1)

variable [PartialOrder P] [Fintype P]

theorem offRank_increase (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (a b : Fin r → P) (le : a ≤ b) (k : Fin r) (hk : k ≠ j)
    (hne : a k ≠ b k) : 1 ≤ offRank ρ j b - offRank ρ j a := by
  let : LocallyFiniteOrder P := Fintype.toLocallyFiniteOrder
  have mon : Monotone ρ := by
    apply (monotone_iff_forall_covBy _).mpr
    intro x y hxy
    linarith only [step x y hxy]
  obtain ⟨v,hv,lt⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne (le k) hne)
  unfold offRank
  rw [← sum_sub_distrib]
  calc
    1 = ρ v - ρ (a k) := (step _ _ hv).symm
    _ ≤ ρ (b k) - ρ (a k) := sub_le_sub (mon lt) le_rfl
    _ ≤ _ := single_le_sum (f:=fun i => ρ (b i) - ρ (a i))
      (fun i _ => sub_nonneg.mpr (mon (le i))) (mem_erase.mpr ⟨hk,mem_univ _⟩)

theorem offRank_zero (ρ : P → ℝ) (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) :
    (∑ x : W r P, offRank ρ j x.val * d x) = 0 := by
  unfold offRank
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro k hk
  have ne := (mem_erase.mp hk).1.symm
  simp only [mul_comm (ρ _) (d _)]
  exact (hd.2.2 k).trans (ite_eq_right ne)

theorem joint (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (H : (Fin r → P) → Bool)
    (hm : Bins.MonoAt j (yes H)) (pos : 0 < ∑ x, yes H x.val * d x) :
    ∃ G : (Fin r → P) → Bool, Monotone (yes G) ∧ (0 < ∑ x, yes G x.val * d x) ∧
      (Ignores j H → Ignores j G) := by
  let h := fun a => yes H a + offRank ρ j a
  have mono : Monotone h := by
    intro a b le
    unfold h
    by_cases same : ∀ k, k ≠ j → a k = b k
    · rw [offRank_eq ρ j a b same]
      exact add_le_add (hm a b same (le j)) le_rfl
    · push Not at same
      obtain ⟨k,hk,ne⟩ := same
      have gap := offRank_increase ρ step j a b le k hk ne
      have one : yes H a ≤ 1 := by unfold yes; split <;> norm_num
      have zero : 0 ≤ yes H b := by unfold yes; split <;> norm_num
      linarith only [gap,one,zero]
  have pos' : 0 < ∑ x : W r P, h x.val * d x := by
    unfold h
    simp only [add_mul,sum_add_distrib,offRank_zero ρ j d hd,add_zero]
    exact pos
  obtain ⟨t,good⟩ := threshold (fun x => h x.val) d hd.2.1 pos'
  let G := fun a => decide (t ≤ h a)
  refine ⟨G,?_,?_,?_⟩
  · intro a b le
    by_cases hp : t ≤ h a
    · simp [yes,G,hp,hp.trans (mono le)]
    · simp [yes,G,hp]
      split <;> norm_num
  · simpa only [yes,G,decide_eq_true_eq,ite_mul,one_mul,zero_mul] using good
  · intro ignores a b same
    have e : h a = h b := by
      unfold h yes
      rw [ignores a b same,offRank_eq ρ j a b same]
    simp only [G,e]

#print axioms offRank_eq
#print axioms offRank_increase
#print axioms offRank_zero
#print axioms joint
end LocalFlags
