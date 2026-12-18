import MarkerSite
import TagLaw
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
The uniform injection is a list of distinct actual sites of the row.
Taking its length to be the stock size gives a uniform ordering.
Prefix events and joint events below use the very same ordered list.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [DecidableEq X] {S : Finset X} {m : ℕ}

def remaining (e : Fin m ↪ ↥S) (a : ℕ) : Finset X :=
  S.filter (fun x => ∀ j : Fin m, j.val < a → (e j).val ≠ x)

theorem remaining_zero (e : Fin m ↪ ↥S) : remaining e 0 = S := by
  simp [remaining]

theorem remaining_nested (e : Fin m ↪ ↥S) {a b : ℕ} (le : a ≤ b) :
    remaining e b ⊆ remaining e a :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
    fun j hj => (mem_filter.mp hx).2 j (hj.trans_le le)⟩

private def prepend (S : Finset X) (i : ↥S) (e : Fin m ↪ ↥(S.erase i.val)) :
    Fin (m+1) ↪ ↥S :=
  let tail : Fin m ↪ ↥S :=
    ⟨fun j => ⟨(e j).val,(mem_erase.mp (e j).property).2⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun t : ↥S => t.val) h))⟩
  ⟨Fin.cons i tail, Fin.cons_injective_of_injective (by
    rintro ⟨j,h⟩
    exact (mem_erase.mp (e j).property).1 (congrArg Subtype.val h)) tail.injective⟩

private def split (S : Finset X) (m : ℕ) :
    (Fin (m+1) ↪ ↥S) ≃ Σ i : ↥S, Fin m ↪ ↥(S.erase i.val) where
  toFun e := ⟨e 0,⟨fun j => ⟨(e j.succ).val, mem_erase.mpr
    ⟨fun h => j.succ_ne_zero <| e.injective (Subtype.ext h),(e j.succ).property⟩⟩,
    fun _ _ h => Fin.succ_injective _ (e.injective (Subtype.ext
      (congrArg (fun t : ↥(S.erase (e 0).val) => t.val) h)))⟩⟩
  invFun x := prepend S x.1 x.2
  left_inv e := by
    ext j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv x := by
    rcases x with ⟨i,e⟩
    rfl

private theorem remaining_succ (S : Finset X) (i : ↥S)
    (e : Fin m ↪ ↥(S.erase i.val)) (a : ℕ) :
    remaining (prepend S i e) (a+1) = remaining e a := by
  ext x
  simp only [remaining,mem_filter,mem_erase]
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨⟨Ne.symm (h 0 (Nat.zero_lt_succ _)),hx⟩,?_⟩
    exact fun j hj => h j.succ (Nat.succ_lt_succ hj)
  rintro ⟨⟨ne,hx⟩,tail⟩
  refine ⟨hx,?_⟩
  intro j
  cases j using Fin.cases with
  | zero => exact fun _ => Ne.symm ne
  | succ i => exact fun h => tail i (Nat.lt_of_succ_lt_succ h)

private theorem split_average (hm : m+1 ≤ S.card)
    (f : (Fin (m+1) ↪ ↥S) → ℝ) :
    mean f = (∑ i : ↥S, mean (fun e : Fin m ↪ ↥(S.erase i.val) =>
      f (prepend S i e))) / S.card := by
  have card (i : ↥S) :
      Fintype.card (Fin m ↪ ↥(S.erase i.val)) = (S.card - 1).descFactorial m := by
    rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin,card_erase_of_mem i.property]
  have full : Fintype.card (Fin (m+1) ↪ ↥S) =
      (S.card - 1).descFactorial m * S.card := by
    have prod := Nat.succ_descFactorial_succ (S.card - 1) m
    rw [show S.card - 1 + 1 = S.card by omega] at prod
    rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin,prod,mul_comm]
  simp only [mean,card,full,Nat.cast_mul,← sum_div,div_div]
  rw [← Equiv.sum_comp (split S m).symm,Fintype.sum_sigma]
  rfl

theorem marker_next (S T : Finset X) (a : ℕ) :
    marker S (a+1) T = (∑ i : ↥S, marker (S.erase i.val) a T) / S.card := by
  rw [Nat.add_comm a,marker_add,marker_expect S 1 (fun R => marker R a T),
      powersetCard_one,sum_map,Nat.choose_one_right]
  simp only [Function.Embedding.coeFn_mk,sdiff_singleton_eq_erase]
  rw [← Finset.sum_attach S (fun i => marker (S.erase i) a T)]
  rfl

theorem ordered_marker (S T : Finset X) {a m : ℕ} (ha : a ≤ m) (hm : m ≤ S.card) :
    mean (fun e : Fin m ↪ ↥S => if remaining e a = T then 1 else 0) =
      marker S a T := by
  induction a generalizing m S with
  | zero =>
    have hp : 0 < Fintype.card (Fin m ↪ ↥S) := by
      rw [Fintype.card_embedding_eq,Fintype.card_coe,Fintype.card_fin]
      exact Nat.descFactorial_pos.mpr hm
    let this : Nonempty (Fin m ↪ ↥S) := Fintype.card_pos_iff.mp hp
    simp only [remaining_zero,mean_const]
    by_cases eq : S = T
    · subst T
      rw [marker_of Subset.rfl (by simp : S.card + 0 = S.card)]
      simp
    simp [marker,powersetCard_zero,eq,filter_singleton]
  | succ a ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [split_average hm,marker_next]
      refine congrArg (fun y : ℝ => y / S.card) (sum_congr rfl (fun i _ => ?_))
      simp only [remaining_succ]
      exact ih (S.erase i.val) (by omega) (by rw [card_erase_of_mem i.property]; omega)

/-- Exact joint mass at two prefix lengths, with no independence assumption. -/
theorem ordered_pair (S R T : Finset X) {a b m : ℕ} (ha : a+b ≤ m) (hm : m ≤ S.card) :
    mean (fun e : Fin m ↪ ↥S => if remaining e a = R ∧ remaining e (a+b) = T then 1 else 0) =
      marker S a R * marker R b T := by
  induction a generalizing m S with
  | zero =>
    by_cases eq : S = R
    · subst R
      rw [marker_of Subset.rfl (by simp : S.card + 0 = S.card)]
      simpa [remaining_zero] using ordered_marker S T (a:=b) (by omega) hm
    simp [remaining_zero,eq,mean,marker,powersetCard_zero]
  | succ a ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_add,split_average hm,marker_next,div_mul_eq_mul_div,sum_mul]
      refine congrArg (fun y : ℝ => y / S.card) (sum_congr rfl (fun i _ => ?_))
      simp only [remaining_succ]
      exact ih (S.erase i.val) (by omega) (by rw [card_erase_of_mem i.property]; omega)

/-- Pair bound for one uniform full ordering of the eligible sites. -/
theorem ordered_pair_le (S R T : Finset X) {a b K : ℕ} (enough : a+b ≤ S.card)
    (hb : 0 < b) (hK : b ≤ K) :
    mean (fun e : Fin S.card ↪ ↥S =>
      if remaining e a = R ∧ remaining e (a+b) = T then 1 else 0) ≤
      marker S a R * ((K:ℝ) / R.card) := by
  rw [ordered_pair S R T enough le_rfl]
  exact marker_pair S R T a hb hK

#print axioms remaining_zero
#print axioms remaining_nested
#print axioms marker_next
#print axioms ordered_marker
#print axioms ordered_pair
#print axioms ordered_pair_le
end
end Reversal
