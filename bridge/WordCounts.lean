import Extension
import Extrema

/-!
Exact finite comparison of strict flag layers with words of weak flags.

A letter is a weak flag at a single coordinate. A word specifies the
entire sequence of product states. The rank profile of a word sums
the ranks at each observation over all coordinates. Only strictly
increasing profiles enter the maximum for strict flags.
-/

namespace History
open FlagWords Finset
open scoped Classical
noncomputable section
universe u
variable {P : Type u} {r n : ℕ} {rank : P → ℕ}

def totalRank (n : ℕ) (rank : P → ℕ) (x : Fin n → P) : ℕ :=
  ∑ i, rank (x i)

variable [PartialOrder P]

theorem totalRank_strict (n : ℕ) (hrank : StrictMono rank) :
    StrictMono (totalRank n rank) := by
  intro x y h
  obtain ⟨le,i,hi⟩ := Pi.lt_def.mp h
  exact sum_lt_sum (fun j _ => hrank.monotone (le j)) ⟨i,mem_univ _,hrank hi⟩

def wordMinimum (r n : ℕ) (P : Type u) [PartialOrder P] : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset (Fin n → P)), WordCover r F ∧ F.card = m}

theorem minimum_eq_wordMinimum_of_extends (he : Extends r (Fin n → P)) :
    minimum r (Fin n → P) = wordMinimum r n P := by
  simp only [minimum, wordMinimum, strict_iff_words he]

def wordProfile (rank : P → ℕ) (w : Fin n → WeakFlag r P) (j : Fin r) : ℕ :=
  ∑ i, rank ((w i).val j)

variable [Fintype P]

/-- Number of all words of length n at profile m, with letters ranging
over weak r-flags. This definition imposes no additional strictness. -/
def coefficient (n : ℕ) (rank : P → ℕ) (m : Fin r → ℕ) : ℕ :=
  ((univ : Finset (Fin n → WeakFlag r P)).filter (fun w => wordProfile rank w = m)).card

/-- Strictly increasing total ranks force distinct adjacent product
states. Individual coordinates may stay constant. -/
theorem layer_card_eq_coefficient (n : ℕ) (rank : P → ℕ)
    {m : Fin r → ℕ} (hm : StrictMono m) :
    (layer (totalRank n rank) m).card = coefficient n rank m := by
  let e := wordEquiv r n P
  unfold coefficient
  refine card_bij'
    (fun x hx => e ⟨x,(mem_layer.mp hx).1.monotone⟩)
    (fun w _ => (e.symm w).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,funext (mem_layer.mp hx).2⟩
  · intro w hw
    have h : ∀ j, totalRank n rank ((e.symm w).val j) = m j :=
      fun j => congrFun (mem_filter.mp hw).2 j
    refine mem_layer.mpr ⟨?_,h⟩
    intro i j lt
    apply lt_of_le_of_ne ((e.symm w).property lt.le)
    intro eq
    exact (hm lt).ne ((h i).symm.trans ((congrArg (totalRank n rank) eq).trans (h j)))
  · intro x _
    rfl
  · intro w _
    rfl

theorem coefficient_le (n : ℕ) (rank : P → ℕ) {m : Fin r → ℕ} (hm : StrictMono m) :
    coefficient n rank m ≤ largest r (totalRank n rank) := by
  rw [← layer_card_eq_coefficient n rank hm]
  exact layer_le _ _

/-- An extendible space contains a strict flag, including the empty
flag when r is zero. Its own profile witnesses positivity. -/
theorem largest_pos_of_extends (he : Extends r (Fin n → P)) (rank : P → ℕ) :
    0 < largest r (totalRank n rank) := by
  obtain ⟨C,hc,_,big⟩ := he ∅ (fun _ h => (notMem_empty _ h).elim) (by simp)
  obtain ⟨D,sub,size⟩ := exists_subset_card_eq big
  have hd : Chain D := fun a ha b hb => hc a (sub ha) b (sub hb)
  obtain ⟨x,_⟩ := enumerate hd size
  let m := totalRank n rank ∘ x.val
  refine lt_of_lt_of_le ?_ (layer_le _ m)
  exact card_pos.mpr ⟨x.val,mem_layer.mpr ⟨x.property,fun _ => rfl⟩⟩

def strictCoefficients (r n : ℕ) (rank : P → ℕ) : Set ℕ :=
  {k | ∃ m : Fin r → ℕ, StrictMono m ∧ coefficient n rank m = k}

/-- The maximum is attained on a strictly increasing rank profile.
There is no need to guess which vector maximizes the coefficient. -/
theorem largest_isGreatest_of_extends [Nonempty P]
    (he : Extends r (Fin n → P)) (hrank : StrictMono rank) :
    IsGreatest (strictCoefficients r n rank) (largest r (totalRank n rank)) := by
  constructor
  · obtain ⟨m,e⟩ := max_profile r (totalRank n rank)
    have h := largest_pos_of_extends he rank
    rw [← e] at h
    obtain ⟨x,hx⟩ := card_pos.mp h
    obtain ⟨strict,prof⟩ := mem_layer.mp hx
    have hm : StrictMono m := by
      have eq : totalRank n rank ∘ x = m := funext prof
      rw [← eq]
      exact (totalRank_strict n hrank).comp strict
    exact ⟨m,hm,(layer_card_eq_coefficient n rank hm).symm.trans e⟩
  · rintro _ ⟨m,hm,rfl⟩
    exact coefficient_le n rank hm

theorem word_sandwich_of_extends [Nonempty P]
    (he : Extends r (Fin n → P)) (hrank : StrictMono rank) :
    0 < sSup (strictCoefficients r n rank) ∧
    ((sSup (strictCoefficients r n rank) : ℕ) : ℝ) ≤ relaxed r (Fin n → P) ∧
    relaxed r (Fin n → P) ≤ wordMinimum r n P := by
  rw [(largest_isGreatest_of_extends he hrank).csSup_eq, ← minimum_eq_wordMinimum_of_extends he]
  exact ⟨largest_pos_of_extends he rank, sandwich (totalRank_strict n hrank) r⟩

variable [BoundedOrder P] [Nontrivial P]

theorem minimum_eq_wordMinimum (hr : r ≤ n + 1) :
    minimum r (Fin n → P) = wordMinimum r n P :=
  minimum_eq_wordMinimum_of_extends (product_extends hr)

theorem wordMinimum_attained (hr : r ≤ n + 1) :
    ∃ F : Finset (Finset (Fin n → P)), WordCover r F ∧ F.card = wordMinimum r n P := by
  obtain ⟨F,hf,e⟩ := attained r (Fin n → P)
  exact ⟨F,(product_strict_iff_words hr F).mp hf,e.trans (minimum_eq_wordMinimum hr)⟩

theorem largest_pos (hr : r ≤ n + 1) (rank : P → ℕ) :
    0 < largest r (totalRank n rank) :=
  largest_pos_of_extends (product_extends hr) rank

theorem largest_isGreatest (hr : r ≤ n + 1) (hrank : StrictMono rank) :
    IsGreatest (strictCoefficients r n rank) (largest r (totalRank n rank)) :=
  largest_isGreatest_of_extends (product_extends hr) hrank

theorem word_sandwich (hr : r ≤ n + 1) (hrank : StrictMono rank) :
    0 < sSup (strictCoefficients r n rank) ∧
    ((sSup (strictCoefficients r n rank) : ℕ) : ℝ) ≤ relaxed r (Fin n → P) ∧
    relaxed r (Fin n → P) ≤ wordMinimum r n P :=
  word_sandwich_of_extends (product_extends hr) hrank

#print axioms totalRank_strict
#print axioms minimum_eq_wordMinimum_of_extends
#print axioms layer_card_eq_coefficient
#print axioms coefficient_le
#print axioms largest_pos_of_extends
#print axioms largest_isGreatest_of_extends
#print axioms word_sandwich_of_extends
#print axioms minimum_eq_wordMinimum
#print axioms wordMinimum_attained
#print axioms largest_pos
#print axioms largest_isGreatest
#print axioms word_sandwich
end
end History
