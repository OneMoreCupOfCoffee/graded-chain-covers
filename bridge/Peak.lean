import ProfilePack
import Shell

/-!
A largest layer of weak words is positive and dominates every strict
layer, including when no strict flag exists. If every letter occurs
then each pair of observations is separated by some positive count.
-/
namespace History
open Finset Types LocalFlags
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

theorem coefficient_sum (n : ℕ) (rank : P → ℕ) (m : Fin r → ℕ) :
    coefficient n rank m = ∑ c ∈ Shell.layer (ranks rank r) n m, mass c := by
  refine Eq.trans ?_ (Shell.card_layer (ranks rank r) n m)
  unfold coefficient
  apply congrArg Finset.card
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rfl

theorem peak [Nonempty P] (n r : ℕ) {rank : P → ℕ} (hr : StrictMono rank) :
    ∃ u : Fin r → ℕ,
      (∀ v, (∑ c ∈ Shell.layer (ranks rank r) n v, mass c) ≤
        ∑ c ∈ Shell.layer (ranks rank r) n u, mass c) ∧
      (largest r (totalRank n rank) : ℝ) ≤
        (∑ c ∈ Shell.layer (ranks rank r) n u, (mass c : ℝ)) ∧
      0 < ∑ c ∈ Shell.layer (ranks rank r) n u, (mass c : ℝ) := by
  let x : W r P := ⟨fun _ => Classical.arbitrary P, monotone_const⟩
  have nonempty : (univ : Finset (Fin n → W r P)).Nonempty :=
    ⟨fun _ => x, mem_univ _⟩
  let f := fun w : Fin n → W r P => coefficient n rank (wordProfile rank w)
  obtain ⟨w,_,eq⟩ := Finset.exists_mem_eq_sup _ nonempty f
  let u := wordProfile rank w
  have pos : 0 < coefficient n rank u :=
    card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have bound (v : Fin r → ℕ) : coefficient n rank v ≤ coefficient n rank u := by
    rcases (words n rank v).eq_empty_or_nonempty with empty|⟨z,hz⟩
    · rw [← words_card,empty,card_empty]
      exact pos.le
    have prof : wordProfile rank z = v := (mem_filter.mp hz).2
    change coefficient n rank v ≤ f w
    rw [← eq, ← prof]
    exact le_sup (f := f) (mem_univ z)
  have strict_le : largest r (totalRank n rank) ≤ coefficient n rank u := by
    obtain ⟨v,e⟩ := max_profile r (totalRank n rank)
    rw [← e]
    rcases (layer (totalRank n rank) v).eq_empty_or_nonempty with empty|⟨z,hz⟩
    · rw [empty,card_empty]
      exact pos.le
    obtain ⟨strict,prof⟩ := mem_layer.mp hz
    have hv : StrictMono v := by
      rw [← show totalRank n rank ∘ z = v from funext prof]
      exact (totalRank_strict n hr).comp strict
    rw [layer_card_eq_coefficient n rank hv]
    exact bound v
  refine ⟨u,?_,?_,?_⟩
  · intro v
    simpa only [coefficient_sum] using bound v
  · rw [← Nat.cast_sum, ← coefficient_sum]
    exact_mod_cast strict_le
  · rw [← Nat.cast_sum, ← coefficient_sum]
    exact_mod_cast pos

theorem type_strict [BoundedOrder P] [Nontrivial P] {rank : P → ℕ} (hr : StrictMono rank)
    (c : W r P → ℕ) (hc : ∀ x, 0 < c x) : StrictMono (Shell.profile (ranks rank r) c) := by
  intro i j hij
  let y : W r P := ⟨fun k => if k < j then ⊥ else ⊤, by
    intro a b h
    by_cases hb : b < j
    · simp only [ite_eq_left hb, ite_eq_left (h.trans_lt hb), le_refl]
    · simp only [ite_eq_right hb, le_top]⟩
  have jump : y.val i < y.val j := by
    simp only [y, ite_eq_left hij, lt_self_iff_false, ite_false]
    exact bot_lt_top
  unfold Shell.profile
  apply sum_lt_sum
  · exact fun x _ => Nat.mul_le_mul_left _ (hr.monotone (x.property hij.le))
  · exact ⟨y,mem_univ _,Nat.mul_lt_mul_of_pos_left (hr jump) (hc y)⟩

#print axioms coefficient_sum
#print axioms peak
#print axioms type_strict
end History
