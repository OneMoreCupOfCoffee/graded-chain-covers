import BoxAverageBase
import TwoHalves

/-! A uniform comparison for any block occupying at least a third
of the sites. The dimensions of the two blocks need not agree. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X Y P : Type} [PartialOrder P] [Fintype P] [Fintype X] [Fintype Y] {r : ℕ}

theorem balanced_groups (Y : Type) [Fintype Y] (hr : 0 < r) :
    ∃ g : Y → Fin r, ∀ j, Fintype.card Y / r ≤ (BoxAverage.group g j).card := by
  let t := Fintype.card Y / r
  have fit : Fintype.card (Fin r × Fin t) ≤ Fintype.card Y := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.mul_div_le _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fit
  let g := Function.extend e Prod.fst (fun _ => (⟨0,hr⟩ : Fin r))
  refine ⟨g,fun j => ?_⟩
  have sub : (univ.image (fun i : Fin t => e (j,i))) ⊆ BoxAverage.group g j := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [BoxAverage.mem_group]
    exact e.injective.extend_apply Prod.fst (fun _ => ⟨0,hr⟩) (j,i)
  have hinj : Function.Injective (fun i : Fin t => e (j,i)) :=
    fun _ _ h => congrArg Prod.snd (e.injective h)
  simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,t] using card_le_card sub

theorem group_scale {d n q : ℕ} (hr : 0 < r) (h : n ≤ 3*d) :
    Real.sqrt ((q:ℝ)/(2*((↑(d/r):ℝ)+1))) * Real.sqrt (n:ℝ) ≤
      Real.sqrt (3*(r:ℝ)*q) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have a : (n:ℝ) ≤ 3 * ((r:ℝ) * ((↑(d/r):ℝ)+1)) := by
    have small : d ≤ r*(d/r+1) := by
      have := Nat.mod_add_div d r
      have := Nat.mod_lt d hr
      rw [Nat.mul_add,Nat.mul_one]
      omega
    exact_mod_cast h.trans (Nat.mul_le_mul_left 3 small)
  nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) q),
    show 0 ≤ (r:ℝ)*q*((↑(d/r):ℝ)+1) by positivity]

def alphaCost (P : Type) [PartialOrder P] [Fintype P] (r : ℕ) : ℝ :=
  Real.sqrt (3*(r:ℝ)*Fintype.card (W r P)) ^ r

def CeilingFor (P : Type) [PartialOrder P] [Fintype P] (r : ℕ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (n : ℕ), n ≤ 3 * Fintype.card Y →
  ∃ C : Finset (Rectangle Y P r),
    (∀ y, ∃ R ∈ C, R.inside y) ∧
    ((∑ R ∈ C, R.fee : ℕ):ℝ) * (Real.sqrt (n:ℝ))^r ≤
      alphaCost P r * (Fintype.card (W r P):ℝ)^Fintype.card Y

def FloorFor (rank : P → ℕ) (r : ℕ) (c : ℝ) (N : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
    c * (Fintype.card (W r P):ℝ)^Fintype.card X ≤
      (peak rank r X:ℝ) * (Real.sqrt (Fintype.card X:ℝ))^r

theorem peak_below [Nonempty P] {rank : P → ℕ} (h : StrictMono rank) (C : Finset (Rectangle Y P r))
    (cover : ∀ y, ∃ R ∈ C, R.inside y) :
    peak rank r Y ≤ ∑ R ∈ C, R.fee := by
  have strict : StrictMono (total rank (X:=Y)) := by
    intro a b lt
    obtain ⟨le,i,hi⟩ := Pi.lt_def.mp lt
    exact sum_lt_sum (fun j _ => h.monotone (le j)) ⟨i,mem_univ _,h hi⟩
  obtain ⟨floor,inner⟩ := History.sandwich strict r
  obtain ⟨T,ord,_⟩ := BandSampler.window_table Unit Y
  have low : peak rank r Y ≤ History.minimum r (Y → P) := Nat.cast_le.mp (floor.trans inner)
  exact low.trans ((untag P Y r).trans (envelope ord () (fun _ => True) C (fun y _ => cover y)))

#print axioms balanced_groups
#print axioms group_scale
#print axioms peak_below
end
end Tickets.Deck.Space
