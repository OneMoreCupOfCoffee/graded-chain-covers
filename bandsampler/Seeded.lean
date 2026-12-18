import Round

/-! One simultaneous matching on a finite collection of consecutive
level pairs. Parents can continue only at their own level and seed,
or terminate with an endpoint in the support of a prescribed kernel. -/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section

structure Kernel (U V : Type) [Fintype U] [Fintype V] where
  k : U → V → ℝ
  nn : ∀ x y, 0 ≤ k x y
  row : ∀ x, ∑ y, k x y = 1
  col : ∀ y, ∑ x, k x y = (Fintype.card U:ℝ) / Fintype.card V

variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]

def Kernel.comp [Nonempty V] (a : Kernel U V) (b : Kernel V E) : Kernel U E where
  k x z := ∑ y, a.k x y * b.k y z
  nn x z := sum_nonneg fun y _ => mul_nonneg (a.nn _ _) (b.nn _ _)
  row x := by
    rw [sum_comm]
    simp only [← mul_sum,b.row,mul_one,a.row]
  col z := by
    rw [sum_comm]
    simp only [← sum_mul,a.col,← mul_sum,b.col]
    have h : (Fintype.card V:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [← mul_div_assoc,div_mul_cancel₀ _ h]

def Kernel.id (U : Type) [Fintype U] [Nonempty U] : Kernel U U where
  k x y := if x = y then 1 else 0
  nn _ _ := by split <;> simp
  row _ := by simp
  col _ := by simp

variable [Nonempty U] [Nonempty V] [Nonempty E]

def ratio (U V : Type) [Fintype U] [Fintype V] : ℝ :=
  (Fintype.card V:ℝ) / Fintype.card U

private theorem taken (u : Kernel U V) (y : V) :
    ∑ x, ratio U V * u.k x y = 1 := by
  have hu : (Fintype.card U:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hv : (Fintype.card V:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_sum,u.col,ratio]
  field_simp

omit [Nonempty V] [Nonempty E] in
private theorem excess (v : Kernel U E) (le : Fintype.card V ≤ Fintype.card U) (z : E) :
    ∑ x, (1 - ratio U V) * v.k x z =
      ((Fintype.card U - Fintype.card V:ℕ):ℝ) / Fintype.card E := by
  have hu : (Fintype.card U:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← mul_sum,v.col,ratio,Nat.cast_sub le,← mul_div_assoc,sub_mul,
    one_mul,div_mul_cancel₀ _ hu]

section
variable {I S : Type} [Fintype I] [Fintype S]
  {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
  (a : ∀ i, Kernel (X i) (Y i)) (b : ∀ i, Kernel (X i) E)

abbrev Side (S : Type) (X : I → Type) := S × (Σ i, X i)

def cost (S : Type) [Fintype S] (X Y : I → Type)
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] : ℕ :=
  Fintype.card S * ∑ i, (Fintype.card (X i) - Fintype.card (Y i))

def child (p : Side S X) (c : Side S Y) : ℝ :=
  ∑ y, if ((p.1,⟨p.2.1,y⟩) : Side S Y) = c then
    ratio (X p.2.1) (Y p.2.1) * (a p.2.1).k p.2.2 y else 0

def endpt (Y : I → Type) [∀ i, Fintype (Y i)] (p : Side S X) (z : E) : ℝ :=
  (1 - ratio (X p.2.1) (Y p.2.1)) * (b p.2.1).k p.2.2 z

def route (p : Side S X) := Sum.elim (child a p) (endpt b Y p)

omit [Nonempty E] [Fintype I] [Fintype S] [∀ i, Nonempty (Y i)] in
private theorem route_nn (le : ∀ i, Fintype.card (Y i) ≤ Fintype.card (X i))
    (p : Side S X) (c : Side S Y ⊕ E) : 0 ≤ route a b p c := by
  cases c with
  | inl c =>
    change 0 ≤ child a p c
    apply sum_nonneg
    intro y _
    split
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ((a _).nn _ _)
    exact le_rfl
  | inr z =>
    apply mul_nonneg _ ((b p.2.1).nn p.2.2 z)
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (Nat.cast_le.mpr (le _)))

omit [Nonempty E] [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] in
private theorem route_row (p : Side S X) : ∑ c, route a b p c = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [route,Sum.elim_inl,Sum.elim_inr,child,endpt]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,← mul_sum,(a _).row,(b _).row,mul_one]
  exact add_sub_cancel _ _

omit [Nonempty E] in
private theorem route_child (c : Side S Y) : ∑ p, route a b p (.inl c) = 1 := by
  obtain ⟨s,i,y⟩ := c
  rw [Fintype.sum_prod_type,sum_eq_single s]
  · rw [Fintype.sum_sigma,sum_eq_single i]
    · simpa [route,child] using taken (a i) y
    · intro j _ ne
      simp [route,child,ne]
    simp
  · intro t _ ne
    simp [route,child,ne]
  simp

omit [Nonempty E] [∀ i, Nonempty (Y i)] in
private theorem route_end (S : Type) [Fintype S]
    (le : ∀ i, Fintype.card (Y i) ≤ Fintype.card (X i)) (z : E) :
    (∑ p : Side S X, route a b p (.inr z)) = (cost S X Y:ℝ) / Fintype.card E := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,route,Sum.elim_inr,endpt]
  simp_rw [fun i => excess (b i) (le i) z]
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_div,← mul_div_assoc]
  simp [cost]

/-- Support for the assignment is explicit. A continuation has
exactly the parent seed and level, and a termination goes to a
positive entry of the endpoint kernel. -/
def Allowed (p : Side S X) : Side S Y ⊕ E → Prop :=
  Sum.elim (fun c => ∃ y, c = (p.1,⟨p.2.1,y⟩) ∧ 0 < (a p.2.1).k p.2.2 y)
    (fun z => 0 < (b p.2.1).k p.2.2 z)

omit [Nonempty E] [Fintype I] [Fintype S] [∀ i, Nonempty (Y i)] in
private theorem live (le : ∀ i, Fintype.card (Y i) ≤ Fintype.card (X i))
    (p : Side S X) (c : Side S Y ⊕ E) (pos : 0 < route a b p c) : Allowed a b p c := by
  cases c with
  | inl c =>
    change 0 < child a p c at pos
    have there : ∃ y, 0 < if ((p.1,⟨p.2.1,y⟩) : Side S Y) = c then
        ratio (X p.2.1) (Y p.2.1) * (a p.2.1).k p.2.2 y else 0 := by
      by_contra! no
      exact pos.not_ge (sum_nonpos fun y _ => no y)
    obtain ⟨y,hy⟩ := there
    split at hy
    next eq =>
      exact ⟨y,eq.symm,pos_of_mul_pos_right hy
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))⟩
    exact (lt_irrefl _ hy).elim
  | inr z =>
    change 0 < (1 - ratio (X p.2.1) (Y p.2.1)) * (b p.2.1).k p.2.2 z at pos
    apply pos_of_mul_pos_right pos
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
      (Nat.cast_le.mpr (le _)))

theorem seeded (S : Type) [Fintype S]
    (le : ∀ i, Fintype.card (Y i) ≤ Fintype.card (X i)) :
    ∃ f : Side S X → Side S Y ⊕ E, (∀ p, Allowed a b p (f p)) ∧
      (∀ c, load f (.inl c) = 1) ∧
      ∀ e, Rounded (cost S X Y) (Fintype.card E) (load f (.inr e)) := by
  obtain ⟨f,h,c,e⟩ := round (cost S X Y) (route a b) (route_nn a b le)
    (route_row a b) (route_child a b) (route_end a b S le)
  exact ⟨f,fun p => live a b le p _ (h p),c,e⟩
end

#print axioms Kernel.comp
#print axioms seeded
end
end BandSampler
