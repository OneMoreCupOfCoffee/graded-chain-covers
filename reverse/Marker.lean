import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
One marker row. S is the stock of initially eligible sites (low for
promotions, high for demotions). Removing a uniformly chosen v-subset
leaves T. The transition is zero when there is insufficient stock.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X] {S R T : Finset X} {v : ℕ}

/-- A finite probability, expressed using the actual subsets drawn. -/
def marker (S : Finset X) (v : ℕ) (T : Finset X) : ℝ :=
  (((S.powersetCard v).filter (fun J => S \ J = T)).card : ℝ) / (S.powersetCard v).card

theorem marker_nonneg (S : Finset X) (v : ℕ) (T : Finset X) :
    0 ≤ marker S v T := by
  unfold marker
  positivity

theorem marker_of (sub : T ⊆ S) (size : T.card + v = S.card) :
    marker S v T = 1 / (S.card.choose v : ℝ) := by
  have eq : (S.powersetCard v).filter (fun J => S \ J = T) = {S \ T} := by
    ext J
    rw [mem_filter,mem_powersetCard,mem_singleton]
    constructor
    · rintro ⟨⟨hs,_⟩,rfl⟩
      exact (Finset.sdiff_sdiff_eq_self hs).symm
    rintro rfl
    refine ⟨⟨sdiff_subset,?_⟩,Finset.sdiff_sdiff_eq_self sub⟩
    rw [card_sdiff_of_subset sub]
    omega
  rw [marker,eq,card_singleton,Nat.cast_one,card_powersetCard]

theorem marker_support (nz : marker S v T ≠ 0) : T ⊆ S ∧ T.card + v = S.card := by
  have ne : ((S.powersetCard v).filter (fun J => S \ J = T)).Nonempty := by
    by_contra h
    exact nz (by simp [marker,not_nonempty_iff_eq_empty.mp h])
  obtain ⟨J,hJ⟩ := ne
  obtain ⟨mem,rfl⟩ := mem_filter.mp hJ
  obtain ⟨sub,hv⟩ := mem_powersetCard.mp mem
  exact ⟨sdiff_subset,hv ▸ card_sdiff_add_card_eq_card sub⟩

theorem marker_sum (S : Finset X) (v : ℕ) :
    (∑ T ∈ S.powerset, marker S v T) = if v ≤ S.card then 1 else 0 := by
  have fiber := sum_fiberwise_of_maps_to (s := S.powersetCard v) (t := S.powerset)
    (g := fun J => S \ J) (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at fiber
  unfold marker
  rw [← sum_div,fiber,card_powersetCard]
  split
  · rename_i hv
    exact div_self (by exact_mod_cast Nat.choose_ne_zero hv)
  rename_i hv
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hv)]

/-- Remove v members of the observed set A to obtain each candidate start.
The remaining observed stock is C. -/
theorem marker_reverse_choices {A C : Finset X} (dis : Disjoint A C) (v : ℕ) :
    (∑ J ∈ A.powersetCard v, marker (J ∪ C) v C) =
      (A.card.choose v : ℝ) / ((C.card + v).choose v : ℝ) := by
  calc
    _ = ∑ _ ∈ A.powersetCard v, (1:ℝ) / ((C.card + v).choose v : ℝ) := by
      refine sum_congr rfl fun J hJ => ?_
      obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
      have size : C.card + v = (J ∪ C).card := by
        rw [card_union_of_disjoint (dis.mono_left sub),sz,add_comm]
      rw [marker_of subset_union_right size,size]
    _ = _ := by rw [sum_const,card_powersetCard,nsmul_eq_mul,mul_one_div]

/-- Sum over all candidate initial stocks, including incompatible starts. -/
theorem marker_reverse_stock (sub : T ⊆ S) (v : ℕ) :
    (∑ R ∈ S.powerset, marker R v T) =
      ((S \ T).card.choose v : ℝ) / ((T.card + v).choose v : ℝ) := by
  let U := S.powerset.filter (fun R => T ⊆ R ∧ T.card + v = R.card)
  have restrict : (∑ R ∈ U, marker R v T) = ∑ R ∈ S.powerset, marker R v T := by
    refine sum_subset (filter_subset _ _) ?_
    intro R hR out
    by_contra nz
    exact out (mem_filter.mpr ⟨hR,marker_support nz⟩)
  rw [← restrict,← marker_reverse_choices (Finset.sdiff_disjoint : Disjoint (S \ T) T) v]
  refine sum_bij' (fun R _ => R \ T) (fun J _ => J ∪ T) ?_ ?_ ?_ ?_ ?_
  · intro R hR
    obtain ⟨m,t,sz⟩ := mem_filter.mp hR
    refine mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left T (mem_powerset.mp m),?_⟩
    rw [card_sdiff_of_subset t]
    omega
  · intro J hJ
    obtain ⟨j,sz⟩ := mem_powersetCard.mp hJ
    obtain ⟨s,d⟩ := subset_sdiff.mp j
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset s sub),subset_union_right,?_⟩
    rw [card_union_of_disjoint d,sz,add_comm]
  · exact fun _ hR => sdiff_union_of_subset (mem_filter.mp hR).2.1
  · intro J hJ
    rw [union_sdiff_self,sdiff_eq_self_of_disjoint (subset_sdiff.mp
      (mem_powersetCard.mp hJ).1).2]
  intro R hR
  rw [sdiff_union_of_subset (mem_filter.mp hR).2.1]

/-- A is the target high set, C the target low set, and I the initial
high set. This sums over every initial assignment on all active sites. -/
theorem marker_reverse {A C : Finset X} (dis : Disjoint A C) (v : ℕ) :
    (∑ I ∈ (A ∪ C).powerset, marker ((A ∪ C) \ I) v C) =
      (A.card.choose v : ℝ) / ((C.card + v).choose v : ℝ) := by
  have rev := marker_reverse_stock (subset_union_right : C ⊆ A ∪ C) v
  rw [union_sdiff_self,sdiff_eq_self_of_disjoint dis] at rev
  rw [← rev]
  refine sum_bij' (fun I _ => (A ∪ C) \ I) (fun R _ => (A ∪ C) \ R)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    ?_ ?_ (fun _ _ => rfl)
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)
  exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powerset.mp h)

/-- Demotions consume the high stock directly. -/
theorem marker_demote {A C : Finset X} (dis : Disjoint A C) (v : ℕ) :
    (∑ I ∈ (A ∪ C).powerset, marker I v A) =
      (C.card.choose v : ℝ) / ((A.card + v).choose v : ℝ) := by
  have rev := marker_reverse_stock (subset_union_right : A ⊆ C ∪ A) v
  rw [union_sdiff_self,sdiff_eq_self_of_disjoint dis.symm,union_comm] at rev
  exact rev

/-- Splitting v draws into two consecutive batches gives precisely the
same law as drawing all v at once. The second stock is the first remainder. -/
theorem marker_add (S : Finset X) (a b : ℕ) (T : Finset X) :
    marker S (a+b) T = ∑ R ∈ S.powerset, marker S a R * marker R b T := by
  by_cases ok : T ⊆ S ∧ T.card + (a+b) = S.card
  · obtain ⟨sub,sz⟩ := ok
    have count : (S \ T).card = a+b := by
      rw [card_sdiff_of_subset sub]
      omega
    have term (R : Finset X) (hR : R ∈ S.powerset) :
        marker S a R * marker R b T = (1 / (S.card.choose a : ℝ)) * marker R b T := by
      by_cases z : marker R b T = 0
      · rw [z,mul_zero,mul_zero]
      have eq := (marker_support z).2
      rw [marker_of (mem_powerset.mp hR) (show R.card + a = S.card by omega)]
    rw [marker_of sub sz,sum_congr rfl term,← mul_sum,marker_reverse_stock sub b,count]
    have formula : (S.card.choose (a+b) : ℝ) * ((a+b).choose b : ℝ) =
        (S.card.choose a : ℝ) * ((T.card+b).choose b : ℝ) := by
      have h := Nat.choose_mul (n:=S.card) (k:=a+b) (s:=a) (by omega)
      rw [Nat.choose_symm_add,show a+b-a = b by omega,show S.card-a = T.card+b by omega] at h
      exact_mod_cast h
    have h1 : 0 < (S.card.choose (a+b) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show a+b ≤ S.card by omega)
    have h2 : 0 < (S.card.choose a : ℝ) := by
      exact_mod_cast Nat.choose_pos (show a ≤ S.card by omega)
    have h3 : 0 < ((T.card+b).choose b : ℝ) := by
      exact_mod_cast Nat.choose_pos (show b ≤ T.card+b by omega)
    rw [div_mul_div_comm,one_mul]
    exact (div_eq_div_iff h1.ne' (mul_pos h2 h3).ne').mpr (by rw [one_mul,← formula,mul_comm])
  have zero : marker S (a+b) T = 0 := by
    by_contra nz
    exact ok (marker_support nz)
  rw [zero]
  symm
  apply sum_eq_zero
  intro R _
  by_cases z : marker S a R = 0
  · rw [z,zero_mul]
  by_cases e : marker R b T = 0
  · rw [e,mul_zero]
  obtain ⟨sr,sa⟩ := marker_support z
  obtain ⟨rt,tb⟩ := marker_support e
  exact (ok ⟨rt.trans sr,by omega⟩).elim

theorem marker_bound (S T : Finset X) {b K : ℕ} (hb : 0 < b) (hK : b ≤ K) :
    marker S b T ≤ (K:ℝ) / S.card := by
  by_cases z : marker S b T = 0
  · rw [z]
    positivity
  obtain ⟨sub,size⟩ := marker_support z
  rw [marker_of sub size]
  have pos : 0 < (S.card.choose b : ℝ) := by
    exact_mod_cast Nat.choose_pos (show b ≤ S.card by omega)
  have sp : 0 < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  apply (div_le_div_iff₀ pos sp).mpr
  rw [one_mul,mul_comm]
  have eq := Nat.add_one_mul_choose_eq (S.card - 1) (b - 1)
  rw [show S.card - 1 + 1 = S.card by omega,show b-1+1 = b by omega] at eq
  have cp := Nat.choose_pos (show b-1 ≤ S.card-1 by omega)
  exact_mod_cast (show S.card ≤ S.card.choose b * K from calc
    _ ≤ S.card * (S.card-1).choose (b-1) := Nat.le_mul_of_pos_right _ cp
    _ = _ := eq
    _ ≤ _ := Nat.mul_le_mul_left _ hK)

/-- Retaining the first hit probability is essential. This bound uses
the remaining stock, even for repeated visits to the same marker row. -/
theorem marker_pair (S R T : Finset X) (a : ℕ) {b K : ℕ} (hb : 0 < b) (hK : b ≤ K) :
    marker S a R * marker R b T ≤ marker S a R * ((K:ℝ) / R.card) :=
  mul_le_mul_of_nonneg_left (marker_bound R T hb hK) (marker_nonneg _ _ _)

#print axioms marker_add
#print axioms marker_bound
#print axioms marker_pair
#print axioms marker_nonneg
#print axioms marker_of
#print axioms marker_support
#print axioms marker_sum
#print axioms marker_reverse_choices
#print axioms marker_reverse_stock
#print axioms marker_reverse
#print axioms marker_demote
end
end Reversal
