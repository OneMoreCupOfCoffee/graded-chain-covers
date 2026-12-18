import Marker

/-!
An individual site need only be among the next b removals.
Even this weaker event has conditional probability b divided by the
stock remaining when a previous prefix has been observed.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X]

theorem marker_expect (S : Finset X) (v : ℕ) (f : Finset X → ℝ) :
    (∑ T ∈ S.powerset, marker S v T * f T) =
      (∑ J ∈ S.powersetCard v, f (S \ J)) / (S.card.choose v : ℝ) := by
  have fiber := sum_fiberwise_of_maps_to (s := S.powersetCard v) (t := S.powerset)
    (g := fun J => S \ J) (fun _ _ => mem_powerset.mpr sdiff_subset) (fun J => f (S \ J))
  rw [← fiber,sum_div]
  refine sum_congr rfl fun T _ => ?_
  have eq : (∑ J ∈ (S.powersetCard v).filter (fun J => S \ J = T), f (S \ J)) =
      ∑ _ ∈ (S.powersetCard v).filter (fun J => S \ J = T), f T :=
    sum_congr rfl (fun _ h => congrArg f (mem_filter.mp h).2)
  rw [marker,eq,card_powersetCard,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem marker_site {S : Finset X} {x : X} (hx : x ∈ S) {b : ℕ} (hb : b ≤ S.card) :
    (∑ T ∈ S.powerset with x ∉ T, marker S b T) = (b:ℝ) / S.card := by
  have eq := marker_expect S b (fun T => if x ∉ T then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at eq
  rw [eq]
  have pos := card_pos.mpr ⟨x,hx⟩
  cases b with
  | zero => simp [powersetCard_zero,hx]
  | succ k =>
    have h : (∑ J ∈ S.powersetCard (k+1), (if x ∉ S \ J then (1:ℝ) else 0)) =
        ∑ _ ∈ (S.erase x).powersetCard k, (1:ℝ) := by
      rw [← sum_filter]
      refine sum_bij' (fun J _ => J.erase x) (fun J _ => insert x J) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      · intro J hJ
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hJ).1
        have mem : x ∈ J := by simpa [hx] using (mem_filter.mp hJ).2
        exact mem_powersetCard.mpr ⟨erase_subset_erase x sub,by rw [card_erase_of_mem mem,sz]; omega⟩
      · intro J hJ
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp hJ
        have out : x ∉ J := fun m => (mem_erase.mp (sub m)).1 rfl
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx
          (sub.trans (erase_subset _ _)),by rw [card_insert_of_notMem out,sz]⟩,?_⟩
        simp
      · exact fun _ hJ => insert_erase (by simpa [hx] using (mem_filter.mp hJ).2)
      exact fun _ hJ => erase_insert (fun m =>
        (mem_erase.mp ((mem_powersetCard.mp hJ).1 m)).1 rfl)
    rw [sum_filter,h,sum_const,card_powersetCard,card_erase_of_mem hx,nsmul_eq_mul,mul_one]
    have cp : 0 < (S.card.choose (k+1) : ℝ) := by exact_mod_cast Nat.choose_pos hb
    have sp : 0 < (S.card : ℝ) := by exact_mod_cast pos
    apply (div_eq_div_iff cp.ne' sp.ne').mpr
    have factor := Nat.add_one_mul_choose_eq (S.card - 1) k
    rw [show S.card-1+1 = S.card by omega] at factor
    rw [mul_comm,mul_comm (Nat.cast (k+1) : ℝ)]
    exact_mod_cast factor

theorem marker_pair_site (S : Finset X) {R : Finset X} {x : X} (hx : x ∈ R)
    (a : ℕ) {b K : ℕ} (hb : b ≤ R.card) (hK : b ≤ K) :
    (∑ T ∈ R.powerset with x ∉ T, marker S a R * marker R b T) ≤
      marker S a R * ((K:ℝ) / R.card) := by
  rw [← mul_sum,marker_site hx hb]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)) (marker_nonneg _ _ _)

#print axioms marker_expect
#print axioms marker_site
#print axioms marker_pair_site
end
end Reversal
