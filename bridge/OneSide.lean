import NoSplit

/-!
Lower midpoint identities alone exclude a split. If the immediate
successors y and z of x are distinct, their prerequisite ideals both
add a single task to the ideal of x. The union has just three extra
subideals. Its midpoint equation contradicts the exact count below x.
-/
namespace Tasks
open Finset
open scoped Classical
variable {A : Type} [PartialOrder A]

private theorem successor_shape
    (merge : ∀ u a b : A, a ≤ u → b ≤ u → a ≤ b ∨ b ≤ a)
    (x y : A) (xy : x ⋖ y) (t : A) : t ≤ y ↔ t = y ∨ t ≤ x := by
  constructor
  · intro ty
    rcases merge y t x ty xy.le with tx | xt
    · exact Or.inr tx
    · rcases xy.eq_or_eq xt ty with e | e
      · exact Or.inr (le_of_eq e)
      · exact Or.inl e
  · rintro (rfl | tx)
    · exact le_rfl
    · exact tx.trans xy.le

variable [Fintype A]

private theorem three_more (x y z : A) (xy : x ⋖ y) (xz : x ⋖ z)
    (sy : ∀ t, t ≤ y ↔ t = y ∨ t ≤ x)
    (sz : ∀ t, t ≤ z ↔ t = z ∨ t ≤ x) :
    sections (LowerSet.Iic y ⊔ LowerSet.Iic z) =
    insert (LowerSet.Iic y ⊔ LowerSet.Iic z)
      (insert (LowerSet.Iic y) (insert (LowerSet.Iic z) (sections (LowerSet.Iic x)))) := by
  ext s
  rw [mem_sections,mem_insert,mem_insert,mem_insert,mem_sections]
  constructor
  · intro sub
    have choices (t : A) (ht : t ∈ s) : (t = y ∨ t ≤ x) ∨ (t = z ∨ t ≤ x) :=
      Or.imp (sy t).mp (sz t).mp (show t ≤ y ∨ t ≤ z from sub ht)
    by_cases hy : y ∈ s
    · have ys := LowerSet.Iic_le.mpr hy
      by_cases hz : z ∈ s
      · exact Or.inl (le_antisymm sub (sup_le ys (LowerSet.Iic_le.mpr hz)))
      · refine Or.inr (Or.inl (le_antisymm ?_ ys))
        intro t ht
        rcases choices t ht with (ty | tx) | (tz | tx)
        · exact le_of_eq ty
        · exact tx.trans xy.le
        · exact (hz (tz ▸ ht)).elim
        · exact tx.trans xy.le
    · by_cases hz : z ∈ s
      · refine Or.inr (Or.inr (Or.inl (le_antisymm ?_ (LowerSet.Iic_le.mpr hz))))
        intro t ht
        rcases choices t ht with (ty | tx) | (tz | tx)
        · exact (hy (ty ▸ ht)).elim
        · exact tx.trans xz.le
        · exact le_of_eq tz
        · exact tx.trans xz.le
      · refine Or.inr (Or.inr (Or.inr ?_))
        intro t ht
        rcases choices t ht with (ty | tx) | (tz | tx)
        · exact (hy (ty ▸ ht)).elim
        · exact tx
        · exact (hz (tz ▸ ht)).elim
        · exact tx
  · rintro (e | e | e | sub)
    · exact le_of_eq e
    · exact e.le.trans le_sup_left
    · exact e.le.trans le_sup_right
    · exact sub.trans ((LowerSet.Iic_le.mpr xy.le).trans le_sup_left)

theorem unique_successor (lower : ∀ b : DownSet A,
    (∑ y : Set.Icc (⊥ : DownSet A) b, (rank (⊥ : DownSet A) + rank b - 2 * rank y.val)) = 0)
    (x y z : A) (xy : x ⋖ y) (xz : x ⋖ z) : y = z := by
  by_contra ne
  let B := LowerSet.Iic x
  let Y := LowerSet.Iic y
  let Z := LowerSet.Iic z
  let U := Y ⊔ Z
  have merge := no_merge_of_sum lower
  have sy := successor_shape merge x y xy
  have sz := successor_shape merge x z xz
  have nyz : ¬ y ≤ z := fun yz => xy.lt.not_ge (((sz y).mp yz).resolve_left ne)
  have nzy : ¬ z ≤ y := fun zy => xz.lt.not_ge (((sy z).mp zy).resolve_left (Ne.symm ne))
  have bys : B ⋖ Y := cover_of_one _ _ y xy.lt.not_ge sy
  have bzs : B ⋖ Z := cover_of_one _ _ z xz.lt.not_ge sz
  have yus : Y ⋖ U := by
    apply cover_of_one Y U z nzy
    intro t
    change (t ≤ y ∨ t ≤ z) ↔ (t = z ∨ t ≤ y)
    rw [sz t]
    exact ⟨fun s => s.elim Or.inr (Or.imp_right (fun le => le.trans xy.le)),
      fun h => h.elim (fun e => Or.inr (Or.inl e)) Or.inl⟩
  have zy : Z ≠ Y := fun e => ne (LowerSet.Iic_injective e.symm)
  have uz : Z < U := lt_of_le_not_ge le_sup_right
    (fun h => nyz (LowerSet.Iic_le.mp (le_sup_left.trans h)))
  have fz : Z ∉ sections B := fun h => bzs.lt.not_ge ((mem_sections _ _).mp h)
  have fy : Y ∉ insert Z (sections B) := by
    rw [mem_insert,mem_sections]
    exact fun h => h.elim zy.symm bys.lt.not_ge
  have fu : U ∉ insert Y (insert Z (sections B)) := by
    rw [mem_insert,mem_insert,mem_sections]
    exact fun h => h.elim yus.lt.ne' (fun e => e.elim uz.ne' (bys.lt.trans yus.lt).not_ge)
  have count : ((sections B).card : ℝ) = rank B + 1 := by
    have c := section_count x (section_balance B (lower B))
      (section_balance (LowerSet.Iio x) (lower _))
    unfold rank
    exact_mod_cast c
  have cards : sections U = insert U (insert Y (insert Z (sections B))) :=
    three_more x y z xy xz sy sz
  have ry : rank Y = rank B + 1 := by linarith only [step _ _ bys]
  have rz : rank Z = rank B + 1 := by linarith only [step _ _ bzs]
  have ru : rank U = rank B + 2 := by linarith only [step _ _ yus,ry]
  have whole := section_balance U (lower U)
  rw [cards,card_insert_of_notMem fu,card_insert_of_notMem fy,card_insert_of_notMem fz,
      sum_insert fu,sum_insert fy,sum_insert fz,ry,rz,ru] at whole
  push_cast at whole
  have forced : 2 * (sections B).card = 3 * rank B + 2 := by
    linarith only [whole,section_balance B (lower B)]
  have old : 0 ≤ rank (LowerSet.Iio x) := Nat.cast_nonneg _
  have pos : 0 < rank B := by
    unfold B
    rw [rank_principal]
    exact add_pos_of_nonneg_of_pos old zero_lt_one
  linarith only [forced,count,pos]

theorem one_side (lower : ∀ b : DownSet A,
    (∑ y : Set.Icc (⊥ : DownSet A) b, (rank (⊥ : DownSet A) + rank b - 2 * rank y.val)) = 0)
    (x a b : A) (ha : x ≤ a) (hb : x ≤ b) : a ≤ b ∨ b ≤ a := by
  obtain ⟨t,⟨ta,tb⟩,maximal⟩ := exists_maximal_of_wellFoundedGT
    (fun v => v ≤ a ∧ v ≤ b) ⟨x,ha,hb⟩
  rcases ta.eq_or_lt with e | lt
  · exact Or.inl (e ▸ tb)
  rcases tb.eq_or_lt with e | lt'
  · exact Or.inr (e ▸ ta)
  obtain ⟨y,ty,ya⟩ := exists_covBy_le_of_lt lt
  obtain ⟨z,tz,zb⟩ := exists_covBy_le_of_lt lt'
  have e := unique_successor lower t y z ty tz
  exact (ty.lt.not_ge (maximal (show y ≤ a ∧ y ≤ b from ⟨ya,e.le.trans zb⟩) ty.le)).elim

#print axioms successor_shape
#print axioms three_more
#print axioms unique_successor
#print axioms one_side
end Tasks
