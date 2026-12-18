import TaskSpace
import LocalFlags
import Ideals

/-!
Compare the two lower intervals ending at the principal ideal of x
and at that ideal with x removed. Their midpoint identities determine
the exact number of ideals below x. Equality in the elementary counting
bound forces every nonempty such ideal to be principal.
-/
namespace Tasks
open Finset LowerSet
open scoped Classical
variable {A : Type} [PartialOrder A] [Fintype A]

theorem pass_sum (s t : DownSet A) (h : LocalFlags.Pass rank s t) :
    (∑ y : Set.Icc s t, (rank s + rank t - 2 * rank y.val)) = 0 :=
  IntervalLaw.flow_sum (fun p : LocalFlags.Arc s t => p.val.1) (fun p => p.val.2) _ h

noncomputable def sections (t : DownSet A) := univ.filter (fun s => s ≤ t)

theorem mem_sections (s t : DownSet A) : s ∈ sections t ↔ s ≤ t := by
  simp [sections]

theorem section_balance (t : DownSet A)
    (eq : (∑ y : Set.Icc (⊥ : DownSet A) t,
      (rank (⊥ : DownSet A) + rank t - 2 * rank y.val)) = 0) :
    (sections t).card * rank t = 2 * ∑ y ∈ sections t, rank y := by
  have e := sum_subtype (p := fun s => s ∈ Set.Icc (⊥ : DownSet A) t)
    (F := inferInstanceAs (Fintype (Set.Icc (⊥ : DownSet A) t))) (sections t)
    (by intro s; simp [mem_sections]) (fun y => rank (⊥ : DownSet A) + rank t - 2 * rank y)
  have zero : rank (⊥ : DownSet A) = 0 := by simp [rank]
  rw [← e,zero,zero_add,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at eq
  exact sub_eq_zero.mp eq

theorem sections_split (x : A) :
    sections (Iic x) = insert (Iic x) (sections (Iio x)) := by
  ext t
  rw [mem_sections,mem_insert,mem_sections]
  constructor
  · intro ht
    by_cases h : x ∈ t
    · exact Or.inl (le_antisymm ht (Iic_le.mpr h))
    · right
      intro a ha
      have hx : a ≤ x := ht ha
      exact hx.lt_of_ne (fun e => h (e ▸ ha))
  · rintro (e | ht)
    · exact le_of_eq e
    · exact ht.trans (show LowerSet.Iio x ≤ LowerSet.Iic x from Set.Iio_subset_Iic_self)

theorem sections_fresh (x : A) : Iic x ∉ sections (Iio x) := by
  simp [mem_sections]

theorem rank_principal (x : A) : rank (Iic x) = rank (Iio x) + 1 := by
  have eq : (univ.filter (fun a => a ∈ Iic x)) =
      insert x (univ.filter (fun a => a ∈ Iio x)) := by
    ext a
    simp [le_iff_lt_or_eq, or_comm]
  unfold rank
  rw [eq,card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one]

theorem section_count (x : A)
    (whole : (sections (Iic x)).card * rank (Iic x) = 2 * ∑ s ∈ sections (Iic x), rank s)
    (part : (sections (Iio x)).card * rank (Iio x) = 2 * ∑ s ∈ sections (Iio x), rank s) :
    (sections (Iic x)).card = (univ.filter (fun a => a ∈ Iic x)).card + 1 := by
  have eq : ((sections (Iic x)).card : ℝ) = rank (Iic x) + 1 := by
    rw [sections_split, card_insert_of_notMem (sections_fresh x), Nat.cast_add, Nat.cast_one,
        sum_insert (sections_fresh x), rank_principal] at whole
    rw [sections_split,card_insert_of_notMem (sections_fresh x),Nat.cast_add,Nat.cast_one,
        rank_principal]
    linarith only [whole,part]
  unfold rank at eq
  exact_mod_cast eq

theorem compare_of_count (x a b : A) (ha : a ≤ x) (hb : b ≤ x)
    (count : (sections (Iic x)).card = (univ.filter (fun v => v ∈ Iic x)).card + 1) :
    a ≤ b ∨ b ≤ a := by
  let S := univ.filter (fun v => v ∈ Iic x)
  have fresh : (⊥ : DownSet A) ∉ S.image LowerSet.Iic := by simp
  have all : insert (⊥ : DownSet A) (S.image LowerSet.Iic) = sections (Iic x) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      rw [mem_sections]
      rcases mem_insert.mp ht with rfl | h
      · exact bot_le
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      exact Iic_le.mpr (mem_filter.mp hv).2
    · rw [card_insert_of_notMem fresh,card_image_of_injective _ Iic_injective,count]
  have u : Iic a ⊔ Iic b ∈ sections (Iic x) :=
    (mem_sections _ _).mpr (sup_le (Iic_le.mpr ha) (Iic_le.mpr hb))
  rw [← all] at u
  rcases mem_insert.mp u with he | hu
  · exact (Iic_ne_bot (le_bot_iff.mp (show Iic a ≤ ⊥ from le_sup_left.trans_eq he))).elim
  obtain ⟨c,_,hc⟩ := mem_image.mp hu
  have ac : a ≤ c := Iic_le.mp (show Iic a ≤ Iic c by rw [hc]; exact le_sup_left)
  have bc : b ≤ c := Iic_le.mp (show Iic b ≤ Iic c by rw [hc]; exact le_sup_right)
  have mem : c ∈ Iic a ⊔ Iic b := by rw [← hc]; exact le_rfl
  rcases mem with ca | cb
  · exact Or.inr (bc.trans ca)
  · exact Or.inl (ac.trans cb)

theorem no_merge_of_sum (lower : ∀ b : DownSet A,
    (∑ y : Set.Icc (⊥ : DownSet A) b, (rank (⊥ : DownSet A) + rank b - 2 * rank y.val)) = 0)
    (x a b : A) (ha : a ≤ x) (hb : b ≤ x) : a ≤ b ∨ b ≤ a :=
  compare_of_count x a b ha hb (section_count x
    (section_balance _ (lower (Iic x))) (section_balance _ (lower (Iio x))))

theorem no_merge (lower : ∀ b : DownSet A, LocalFlags.Pass rank ⊥ b)
    (x a b : A) (ha : a ≤ x) (hb : b ≤ x) : a ≤ b ∨ b ≤ a :=
  no_merge_of_sum (fun t => pass_sum _ _ (lower t)) x a b ha hb

#print axioms pass_sum
#print axioms mem_sections
#print axioms section_balance
#print axioms sections_split
#print axioms sections_fresh
#print axioms rank_principal
#print axioms section_count
#print axioms compare_of_count
#print axioms no_merge_of_sum
#print axioms no_merge
end Tasks
