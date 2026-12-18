import BinomialPeak
import Mathlib.Analysis.Real.Sqrt

/-! The full intervals of a strict rectangle record every high subset
exactly once. This yields a fee bound uniform in the number of sites. -/
namespace Tickets.Deck.Space.Free
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} [PartialOrder P] {r : ℕ}

def Full (R : Rectangle X P r) : Prop :=
  ∀ j, (R.band j).base = 0 ∧ (R.band j).span = (R.band j).sites.card

abbrev Choices (R : Rectangle X P r) := ∀ j, ↥(R.band j).sites.powerset

def realize (R : Rectangle X P r) (a : Choices R) (x : X) : W r P :=
  ⟨fun j => R.point j (a j).val x,by
    intro i j h
    rcases h.eq_or_lt with h|h
    · rw [h]
    exact R.before h _ _ x⟩

theorem realize_inside (R : Rectangle X P r) (full : Full R) (a : Choices R) :
    R.inside (realize R a) := by
  intro j
  have sub := mem_powerset.mp (a j).property
  refine ⟨(a j).val,⟨sub,?_,?_⟩,rfl⟩
  · rw [(full j).1]
    exact Nat.zero_le _
  rw [(full j).1,(full j).2,zero_add]
  exact card_le_card sub

theorem realize_injective (R : Rectangle X P r) (strict : R.strict) :
    Function.Injective (realize R) := by
  intro a b h
  funext j
  apply Subtype.ext
  ext x
  have eq : R.point j (a j).val x = R.point j (b j).val x :=
    congrArg (fun y => (y x).val j) h
  by_cases ha : x ∈ (a j).val
  · by_cases hb : x ∈ (b j).val
    · exact iff_of_true ha hb
    rw [Rectangle.point,Rectangle.point,ite_eq_left ha,ite_eq_right hb] at eq
    exact ((strict j x (mem_powerset.mp (a j).property ha)).ne eq.symm).elim
  by_cases hb : x ∈ (b j).val
  · rw [Rectangle.point,Rectangle.point,ite_eq_right ha,ite_eq_left hb] at eq
    exact ((strict j x (mem_powerset.mp (b j).property hb)).ne eq).elim
  exact iff_of_false ha hb

variable [Fintype X] [Fintype P]

theorem population (R : Rectangle X P r) (full : Full R) (strict : R.strict) :
    (univ.filter R.inside).card = ∏ j, 2^(R.band j).sites.card := by
  have eq : univ.filter R.inside = univ.image (realize R) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h
      choose a ha eq using h
      refine ⟨fun j => ⟨a j,mem_powerset.mpr (ha j).1⟩,?_⟩
      funext x
      exact Subtype.ext (funext fun j => (congrFun (eq j) x).symm)
    · rintro ⟨a,rfl⟩
      exact realize_inside R full a
  rw [eq,card_image_of_injective _ (realize_injective R strict),card_univ,
    Fintype.card_pi]
  simp only [Fintype.card_coe,card_powerset]

theorem price (f k : ℕ) :
    (f.choose k:ℝ) ≤ (2:ℝ)^f * (1 / Real.sqrt ((f:ℝ)+1)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  exact_mod_cast binomial_peak f k

theorem fee_bound (R : Rectangle X P r) (full : Full R) (strict : R.strict) :
    (R.fee:ℝ) ≤ ((univ.filter R.inside).card:ℝ) *
      ∏ j, 1 / Real.sqrt (((R.band j).sites.card:ℝ) + 1) := by
  rw [population R full strict,Rectangle.fee,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun _ _ => price _ _)

#print axioms realize_inside
#print axioms realize_injective
#print axioms population
#print axioms price
#print axioms fee_bound

end
end Tickets.Deck.Space.Free
