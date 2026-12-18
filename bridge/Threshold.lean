import SeparationLaw

/-!
A single monotone yes/no predicate detects failure. Split off the top
level of a real-valued score, and induct on the remaining set of levels.
-/
namespace LocalFlags
open Finset
open scoped Classical

theorem threshold {X : Type} [Fintype X] (h d : X → ℝ) (zero : ∑ x, d x = 0)
    (pos : 0 < ∑ x, h x * d x) :
    ∃ t : ℝ, 0 < ∑ x, if t ≤ h x then d x else 0 := by
  have aux (S : Finset ℝ) (f : X → ℝ) (mem : ∀ x, f x ∈ S)
      (tails : ∀ t : ℝ, (∑ x, if t ≤ f x then d x else 0) ≤ 0) :
      (∑ x, f x * d x) ≤ 0 := by
    induction S using Finset.strongInductionOn generalizing f
    rename_i S ih
    ·
      rcases S.eq_empty_or_nonempty with e | ne
      · exact sum_nonpos (fun x _ => False.elim (by have hx := mem x; simp [e] at hx))
      let u := S.max' ne
      have le (x : X) : f x ≤ u := le_max' S _ (mem x)
      rcases (S.erase u).eq_empty_or_nonempty with emp | many
      · have all (x : X) : f x = u := by
          by_contra hx
          have a := mem_erase.mpr ⟨hx,mem x⟩
          simp [emp] at a
        simp only [all, ← mul_sum, zero, mul_zero, le_refl]
      let v := (S.erase u).max' many
      have vm : v ∈ S.erase u := max'_mem _ _
      have vu : v < u := lt_of_le_of_ne (le_max' S _ (mem_of_mem_erase vm)) (mem_erase.mp vm).1
      have low (x : X) (hx : f x ≠ u) : f x ≤ v :=
        le_max' _ _ (mem_erase.mpr ⟨hx, mem x⟩)
      let g (x : X) := min (f x) v
      have gm (x : X) : g x ∈ S.erase u := by
        by_cases hx : f x = u
        · simpa [g,hx,min_eq_right vu.le] using vm
        · unfold g
          rw [min_eq_left (low x hx)]
          exact mem_erase.mpr ⟨hx,mem x⟩
      have gt (t : ℝ) : (∑ x, if t ≤ g x then d x else 0) ≤ 0 := by
        by_cases ht : t ≤ v
        · simpa [g,le_min_iff,ht] using tails t
        · simp [g,ht]
      have recu := ih _ (erase_ssubset (max'_mem S ne)) g gm gt
      have eq (x : X) :
          f x * d x = g x * d x + (u-v)*(if u ≤ f x then d x else 0) := by
        by_cases ge : u ≤ f x
        · have e := le_antisymm (le x) ge
          unfold g
          rw [ite_eq_left ge,e,min_eq_right vu.le]
          ring
        · unfold g
          rw [ite_eq_right ge,min_eq_left (low x (fun e => ge e.ge))]
          ring
      simp only [eq,sum_add_distrib,← mul_sum]
      exact add_nonpos recu (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr vu.le) (tails u))
  by_contra! no
  exact pos.not_ge (aux (univ.image h) h (fun x => mem_image_of_mem _ (mem_univ _)) no)

variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P] {r : ℕ}

noncomputable def yes (H : (Fin r → P) → Bool) (x : Fin r → P) : ℝ :=
  if H x then 1 else 0

theorem binary (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) (fail : ¬ Tests ρ r) :
    ∃ (j : Fin r) (d : W r P → ℝ) (H : (Fin r → P) → Bool),
      Dual ρ j d ∧ Bins.MonoAt j (yes H) ∧ 0 < ∑ x, yes H x.val * d x := by
  obtain ⟨j,d,h,hd,hm,pos⟩ := separator ρ step hr fail
  obtain ⟨t,good⟩ := threshold (fun x => h x.val) d hd.2.1 pos
  let H := fun x => decide (t ≤ h x)
  refine ⟨j,d,H,hd,?_,?_⟩
  · intro a b he hl
    have le := hm a b he hl
    by_cases q : t ≤ h a
    · simp [yes,H,q,q.trans le]
    · simp [yes,H,q]
      split <;> norm_num
  · simpa [H,yes,ite_mul] using good

#print axioms threshold
#print axioms binary
end LocalFlags
