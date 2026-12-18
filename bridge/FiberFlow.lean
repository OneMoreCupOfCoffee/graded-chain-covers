import LocalFlags

/-!
At cut j, the other entries partition the weak flags into disjoint
intervals. All moves stay in their own interval. The monotone tests
for nonnegative flow restrict and extend across this partition.
-/
namespace LocalFlags
open Finset
open scoped Classical

/-- A displacement dropping by two along every edge has the test
criterion obtained by taking minus half the displacement as rank. -/
theorem drop_test {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (lo hi : E → V) (d : V → ℝ) (drop : ∀ e, d (lo e) - d (hi e) = 2) :
    IntervalLaw.Flow lo hi d ↔ ∀ h : V → ℝ, (∀ e, h (lo e) ≤ h (hi e)) →
      (∑ x, h x * d x) ≤ 0 := by
  let z := fun x => -(d x) / 2
  have inc : ∀ e, z (hi e) - z (lo e) = 1 := by
    intro e
    unfold z
    linarith only [drop e]
  constructor
  · rintro ⟨p,hp,hd⟩ h hm
    exact Flux.edge_nonpositive lo hi p hp d h hd hm
  · intro test
    have eq : d = fun x => 2 * (-z x) := by funext x; unfold z; ring
    rw [eq, IntervalLaw.flow_double lo hi (fun x => -z x), IntervalLaw.flow_iff_test lo hi z inc]
    intro h hm
    have bound := test h hm
    rw [eq] at bound
    simp only [mul_left_comm (h _) (2 : ℝ), ← mul_sum] at bound
    linarith only [bound]

variable {P : Type} [PartialOrder P] [BoundedOrder P] {r : ℕ}

def place (j : Fin r) (x : W r P) (t : Set.Icc (left j x) (right j x)) : W r P :=
  ⟨fun k => if k = j then t.val else x.val k, by
    intro a b hab
    by_cases ha : a = j
    · subst a
      by_cases hb : b = j
      · subst b
        exact le_rfl
      simp only [ite_true, hb, ite_false]
      refine le_trans t.property.2 ?_
      unfold right
      split
      · apply x.property
        change j.val + 1 ≤ b.val
        omega
      · omega
    · by_cases hb : b = j
      · subst b
        simp only [ha, ite_false, ite_true]
        refine le_trans ?_ t.property.1
        unfold left
        split
        · apply x.property
          change a.val ≤ j.val-1
          omega
        · omega
      · simp only [ha,hb,ite_false]
        exact x.property hab⟩

theorem place_at (j : Fin r) (x : W r P) (t : Set.Icc (left j x) (right j x)) :
    (place j x t).val j = t.val := by simp [place]

theorem place_same (j : Fin r) (x : W r P) (t : Set.Icc (left j x) (right j x)) :
    Same j x (place j x t) := by
  intro k hk
  simp [place,hk]

def pick (j : Fin r) (x y : W r P) (hy : Same j x y) : Set.Icc (left j x) (right j x) :=
  ⟨y.val j, by
    obtain ⟨l,r⟩ := same_bounds j x y hy
    rw [l,r]
    exact bounds j y⟩

theorem pick_place (j : Fin r) (x : W r P) (t : Set.Icc (left j x) (right j x)) :
    pick j x (place j x t) (place_same j x t) = t :=
  Subtype.ext (place_at j x t)

theorem place_pick (j : Fin r) (x y : W r P) (hy : Same j x y) :
    place j x (pick j x y hy) = y := by
  apply Subtype.ext
  funext k
  by_cases hk : k = j
  · subst k
    exact place_at j x _
  · exact ((place_same j x _ k hk).symm.trans (hy k hk))

theorem place_D (ρ : P → ℝ) (j : Fin r) (x : W r P)
    (t : Set.Icc (left j x) (right j x)) :
    D ρ j (place j x t) = ρ (left j x) + ρ (right j x) - 2 * ρ t.val := by
  obtain ⟨hl,hr⟩ := same_bounds j x _ (place_same j x t)
  rw [D,← hl,← hr,place_at]

variable [Fintype P]

theorem fiber_sum (j : Fin r) (x : W r P) (h : W r P → ℝ) :
    (∑ y : W r P with Same j x y, h y) =
      ∑ t : Set.Icc (left j x) (right j x), h (place j x t) := by
  symm
  refine sum_bij (fun t _ => place j x t) (fun t _ =>
    mem_filter.mpr ⟨mem_univ _,place_same j x t⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ e
    apply Subtype.ext
    rw [← place_at j x a,← place_at j x b,e]
  · intro y hy
    have hxy := (mem_filter.mp hy).2
    exact ⟨pick j x y hxy,mem_univ _,place_pick j x y hxy⟩

omit [BoundedOrder P] in
theorem sum_fibers_nonpos (j : Fin r) (h : W r P → ℝ)
    (hc : ∀ x, (∑ y : W r P with Same j x y, h y) ≤ 0) :
    (∑ y, h y) ≤ 0 := by
  have tag (x y : W r P) : Same j y = Same j x ↔ Same j x y := by
    constructor
    · intro e
      rw [← e]
      exact fun _ _ => rfl
    · intro e
      funext z
      exact propext ⟨fun u k hk => (e k hk).trans (u k hk),
        fun u k hk => (e k hk).symm.trans (u k hk)⟩
  let key : W r P → W r P → Prop := Same j
  have hit : ∀ x ∈ univ, key x ∈ univ.image key := fun x hx => mem_image_of_mem key hx
  rw [← sum_fiberwise_of_maps_to hit h]
  apply sum_nonpos
  intro l hl
  obtain ⟨x,_,rfl⟩ := mem_image.mp hl
  simp only [key,tag]
  exact hc x

theorem flow_test (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (j : Fin r) :
    Flow j (D ρ j) ↔ ∀ h : W r P → ℝ, (∀ e : Step P j, h e.val.1 ≤ h e.val.2) →
      (∑ y, h y * D ρ j y) ≤ 0 := by
  unfold Flow
  apply drop_test
  rintro ⟨⟨x,y⟩,hs,hc⟩
  change D ρ j x - D ρ j y = 2
  obtain ⟨hl,hr⟩ := same_bounds j x y hs
  rw [D,D,hl,hr]
  linarith only [step _ _ hc]

omit [BoundedOrder P] in
theorem pass_test (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (a b : P) :
    Pass ρ a b ↔ ∀ h : Set.Icc a b → ℝ, (∀ e : Arc a b, h e.val.1 ≤ h e.val.2) →
      (∑ t, h t * (ρ a + ρ b - 2 * ρ t.val)) ≤ 0 := by
  unfold Pass
  apply drop_test
  intro e
  linarith only [step _ _ e.property]


/-- A test on one interval extends by zero because no step can leave
the fiber. Conversely, restrict a global test to each interval, then
sum the inequalities once per fiber. -/
theorem flow_iff_required (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1) (j : Fin r) :
    Flow j (D ρ j) ↔ Required ρ j := by
  rw [flow_test ρ step]
  constructor
  · intro allTests x
    rw [pass_test ρ step]
    intro h hm
    let g : W r P → ℝ := fun y => if hy : Same j x y then h (pick j x y hy) else 0
    have onFiber (t : Set.Icc (left j x) (right j x)) : g (place j x t) = h t := by
      rw [show g (place j x t) = _ from dite_eq_left (place_same j x t), pick_place]
    have mono : ∀ e : Step P j, g e.val.1 ≤ g e.val.2 := by
      rintro ⟨⟨y,z⟩,hs,hc⟩
      change g y ≤ g z
      have eq : Same j x y ↔ Same j x z :=
        ⟨fun hy k hk => (hy k hk).trans (hs k hk),
         fun hz k hk => (hz k hk).trans (hs k hk).symm⟩
      unfold g
      by_cases hy : Same j x y
      · have hz := eq.mp hy
        rw [dite_eq_left hy,dite_eq_left hz]
        exact hm ⟨(pick j x y hy,pick j x z hz),hc⟩
      · rw [dite_eq_right hy,dite_eq_right (mt eq.mpr hy)]
    calc
      _ = ∑ t : Set.Icc (left j x) (right j x), g (place j x t) * D ρ j (place j x t) := by
        simp only [onFiber,place_D]
      _ = ∑ y : W r P with Same j x y, g y * D ρ j y :=
        (fiber_sum j x (fun y => g y * D ρ j y)).symm
      _ = ∑ y, g y * D ρ j y := by
        apply sum_subset (filter_subset _ _)
        intro y hy hn
        have off : ¬ Same j x y := fun hxy => hn (mem_filter.mpr ⟨hy,hxy⟩)
        simp [g,off]
      _ ≤ 0 := allTests g mono
  · intro req h hm
    apply sum_fibers_nonpos j
    intro x
    rw [fiber_sum]
    simp only [place_D]
    apply (pass_test ρ step _ _).mp (req x) (fun t => h (place j x t))
    intro e
    refine hm ⟨(place j x e.val.1, place j x e.val.2),?_,?_⟩
    · intro k hk
      exact ((place_same j x e.val.1 k hk).symm.trans (place_same j x e.val.2 k hk))
    · simp only [place_at]
      exact e.property

#print axioms flow_iff_required

#print axioms drop_test
#print axioms place_at
#print axioms place_same
#print axioms pick_place
#print axioms place_pick
#print axioms place_D
#print axioms fiber_sum
#print axioms sum_fibers_nonpos
#print axioms flow_test
#print axioms pass_test
end LocalFlags
