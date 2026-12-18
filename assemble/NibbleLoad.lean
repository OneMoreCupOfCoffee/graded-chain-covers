import NibbleBase

/-! Consequences of unit weighted degrees and bounded pair weights.
All edges are indexed, so repetitions and empty edges are permitted. -/
noncomputable section
namespace Dasef.Nibble
open Finset
open scoped Classical
variable {E V : Type} [Fintype E] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ : ℝ}

private theorem test_nonneg (p : Prop) [Decidable p] {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ if p then a else 0 := by
  split
  · exact ha
  · exact le_rfl

/-- Choose a single common vertex if one exists. Each further hit contributes
to the ordered pair count with that first vertex. -/
private theorem hits (D A : Finset V) {a : ℝ} (ha : 0 ≤ a) :
    (if Disjoint D A then 0 else a) ≤ (∑ v ∈ A, if v ∈ D then a else 0) ∧
    (∑ v ∈ A, if v ∈ D then a else 0) ≤ (if Disjoint D A then 0 else a) +
      ∑ u ∈ A, ∑ v ∈ A.erase u, if u ∈ D ∧ v ∈ D then a else 0 := by
  by_cases h : Disjoint D A
  · have hz : (∑ v ∈ A, if v ∈ D then a else 0) = 0 := by
      exact sum_eq_zero fun _ hv => ite_eq_right (disjoint_right.mp h hv)
    rw [ite_eq_left h,hz,zero_add]
    exact ⟨le_rfl,sum_nonneg fun _ _ => sum_nonneg fun _ _ => test_nonneg _ ha⟩
  obtain ⟨u,hu,hA⟩ := not_disjoint_iff.mp h
  rw [ite_eq_right h,← add_sum_erase A _ hA,ite_eq_left hu]
  constructor
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => test_nonneg _ ha)
  · apply add_le_add_right
    refine le_trans ?_ (single_le_sum (fun _ _ =>
      sum_nonneg fun _ _ => test_nonneg _ ha) hA)
    simp only [hu,true_and,le_refl]

private theorem total_hits (h : Regular B S w κ) (A : Finset V) (hA : A ⊆ S) :
    (∑ i, ∑ v ∈ A, if v ∈ B i then w i else 0) = (A.card : ℝ) := by
  rw [sum_comm]
  have h1 (v : V) (hv : v ∈ A) : deg B w v = 1 := (h.unit v).trans (ite_eq_left (hA hv))
  change (∑ v ∈ A, deg B w v) = _
  rw [sum_congr rfl h1,sum_const,nsmul_eq_mul,mul_one]

private theorem erase_pairs (h : Regular B S w κ) (hk : 0 ≤ κ) (A : Finset V) (v : V) :
    (∑ i, ∑ u ∈ A.erase v, if v ∈ B i ∧ u ∈ B i then w i else 0) ≤
      (A.card : ℝ) * κ := by
  rw [sum_comm]
  change (∑ u ∈ A.erase v, pair B w v u) ≤ _
  refine le_trans (sum_le_sum fun u hu => h.small v u (mem_erase.mp hu).1.symm) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) hk

theorem load_bounds (h : Regular B S w κ) (hk : 0 ≤ κ) (A : Finset V) (hA : A ⊆ S) :
    (A.card : ℝ) - (A.card : ℝ)^2 * κ ≤ load B w A ∧ load B w A ≤ A.card := by
  have ht := total_hits B S w h A hA
  constructor
  · rw [sub_le_iff_le_add]
    have he := sum_le_sum (s := univ) (fun i _ => (hits (B i) A (h.nonneg i)).2)
    rw [ht,sum_add_distrib] at he
    refine he.trans (add_le_add_right ?_ _)
    rw [sum_comm]
    refine le_trans (sum_le_sum fun u _ => erase_pairs B S w h hk A u) ?_
    rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
  · exact (sum_le_sum fun i _ => (hits (B i) A (h.nonneg i)).1).trans_eq ht

theorem card_le_mass (h : Regular B S w κ) (hsize : ∀ i, (B i).card ≤ s) :
    (S.card : ℝ) ≤ (s : ℝ) * ∑ i, w i := by
  rw [← total_hits B S w h S (Subset.refl _),mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans (hsize i))) (h.nonneg i)

/-- Ordered, independent edge draws at v. A further shared vertex can
be charged to one of the at most s other vertices in the first edge. -/
theorem overlap (h : Regular B S w κ) (hk : 0 ≤ κ) (hsize : ∀ i, (B i).card ≤ s)
    (v : V) (hv : v ∈ S) :
    (∑ i, ∑ j, if v ∈ B i ∧ v ∈ B j ∧ ¬ (B i ∩ B j ⊆ {v}) then w i * w j else 0)
      ≤ (s : ℝ) * κ := by
  have ht : deg B w v = 1 := (h.unit v).trans (ite_eq_left hv)
  refine le_trans (b := deg B w v * ((s : ℝ) * κ)) ?_ (by rw [ht,one_mul])
  rw [deg,sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : v ∈ B i
  · rw [ite_eq_left hi]
    have hb := (erase_pairs B S w h hk (B i) v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hsize i)) hk)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (h.nonneg i))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hn (u : V) (_ : u ∈ (B i).erase v) :
        0 ≤ if v ∈ B j ∧ u ∈ B j then w j else 0 := test_nonneg _ (h.nonneg j)
    split
    next hj =>
      obtain ⟨u,hu,he⟩ := Finset.not_subset.mp hj.2.2
      have hmem : u ∈ (B i).erase v :=
        mem_erase.mpr ⟨fun e => he (mem_singleton.mpr e),(mem_inter.mp hu).1⟩
      refine mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
      exact le_trans (ite_eq_left (And.intro hj.2.1 (mem_inter.mp hu).2)).ge (single_le_sum hn hmem)
    next => exact mul_nonneg (h.nonneg i) (sum_nonneg hn)
  · simp [hi]

#print axioms load_bounds
#print axioms card_le_mass
#print axioms overlap
end Dasef.Nibble
