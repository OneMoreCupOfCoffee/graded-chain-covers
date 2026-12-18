import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary stock, midpoint, marker and seed tolerances.
The span cost is independent of the final row multiplier. All marker
requirements can be met after the rounding threshold is known. -/
namespace Tickets.Deck.Space
open Filter
open scoped Topology
noncomputable section

def Elementary (r q s T L S m d : ℕ) (δ e : ℝ) : Prop :=
  let t := s^48*d
  let b := t^2
  let w := 2*T*d
  let K := s^128
  let η := 2*(q:ℝ)*((s:ℝ)*t + w)/(b:ℝ)
  0 < m ∧ 0 < d ∧ 0 < δ ∧ δ ≤ 1/4 ∧ η ≤ 1/2 ∧
    2*((s:ℝ)*t+w) ≤ (b:ℝ)/q ∧
    (K:ℝ) ≤ δ*((m:ℝ)/q) ∧ (K:ℝ)+L ≤ ((m:ℝ)/q)/2 ∧
    ((r*K:ℕ):ℝ)*(4*δ) ≤ e/8 ∧
    ((w*r:ℕ):ℝ)*(2*η) ≤ e/8 ∧
    ((2*r*K:ℕ):ℝ)*(1-(1-1/(S:ℝ))) ≤ e/8

namespace Scalar

def widthCost (r q T s : ℕ) :=
  (8:ℝ)*T*r*q/(s:ℝ)^47 + (16:ℝ)*T^2*r*q/(s:ℝ)^96

theorem width_zero (r q T : ℕ) :
    Tendsto (widthCost r q T) atTop (𝓝 0) := by
  have rise (k : ℕ) (h : k ≠ 0) : Tendsto (fun s : ℕ => (s:ℝ)^k) atTop atTop :=
    (tendsto_pow_atTop h).comp tendsto_natCast_atTop_atTop
  have a := (rise 47 (by decide)).const_div_atTop ((8:ℝ)*T*r*q)
  have b := (rise 96 (by decide)).const_div_atTop ((16:ℝ)*T^2*r*q)
  have both := a.add b
  rw [zero_add] at both
  exact both

theorem width_eq (r q T : ℕ) {s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    let t := s^48*d
    let b := t^2
    let w := 2*T*d
    let η := 2*(q:ℝ)*((s:ℝ)*t+w)/(b:ℝ)
    ((w*r:ℕ):ℝ)*(2*η) = widthCost r q T s := by
  dsimp only [widthCost]
  push_cast
  field_simp
  ring

theorem row_large (q T : ℕ) (hq : 0 < q) {s : ℕ} (hs : 0 < s) :
    ∀ᶠ d : ℕ in atTop, 0 < d ∧
      let t := s^48*d
      let b := t^2
      let w := 2*T*d
      2*(q:ℝ)*((s:ℝ)*t+w)/(b:ℝ) ≤ 1/2 ∧ 2*((s:ℝ)*t+w) ≤ (b:ℝ)/q := by
  obtain ⟨D,hD⟩ := exists_nat_gt ((4:ℝ)*q*((s:ℝ)^49+2*T))
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop (0:ℕ)] with d big hd
  refine ⟨hd,?_⟩
  dsimp only
  push_cast
  have high := hD.le.trans (Nat.cast_le.mpr big)
  have a : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have lim : 4*(q:ℝ)*((s:ℝ)*(s^48*d)+2*T*d) ≤ ((s:ℝ)^48*d)^2 := by
    calc
      _ = 4*(q:ℝ)*((s:ℝ)^49+2*T)*d := by ring
      _ ≤ (d:ℝ)*d := mul_le_mul_of_nonneg_right high (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← sq]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ a)) _
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith only [lim]
  rw [le_div_iff₀ (by positivity)]
  linarith only [lim,sq_nonneg ((s:ℝ)^48*d)]

theorem reserve (K L q : ℕ) (hq : 0 < q) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 0 < m ∧ (K:ℝ) ≤ δ*((m:ℝ)/q) ∧
      (K:ℝ)+L ≤ ((m:ℝ)/q)/2 := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((K:ℝ)/δ*q)
  obtain ⟨b,hb⟩ := exists_nat_gt (((K:ℝ)+L)*2*q)
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop a,eventually_ge_atTop b]
    with m hm ma mb
  refine ⟨hm,?_,?_⟩
  · rw [← div_le_iff₀' hd,le_div_iff₀ (by positivity)]
    exact ha.le.trans (Nat.cast_le.mpr ma)
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  exact hb.le.trans (Nat.cast_le.mpr mb)

theorem denominator (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ L : ℕ, 0 < L ∧ x/L ≤ a := by
  obtain ⟨L,high⟩ := exists_nat_gt (max (x/a) 0)
  have hp : (0:ℝ) < L := (le_max_right _ _).trans_lt high
  refine ⟨L,Nat.cast_pos.mp hp,?_⟩
  rw [div_le_iff₀ hp,← div_le_iff₀' ha]
  exact (le_max_left _ _).trans high.le

theorem tolerance (x : ℝ) (hx : 0 < x) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ x*(4*δ) ≤ e/8 := by
  let δ := min ((1:ℝ)/4) (e/(32*x))
  refine ⟨δ,lt_min (by norm_num) (by positivity),min_le_left _ _,?_⟩
  have bound : δ*(32*x) ≤ e := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  linarith only [bound]

#print axioms width_zero
#print axioms width_eq
#print axioms row_large
#print axioms reserve
#print axioms denominator
#print axioms tolerance
end Scalar

theorem elementary_choices (r q T : ℕ) (hr : 0 < r) (hq : 0 < q) (_hT : 0 < T)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ s : ℕ in atTop, ∀ κ : ℝ, 0 < κ →
      ∃ (L S : ℕ) (δ : ℝ), 0 < L ∧ 0 < S ∧ 0 < δ ∧ ((s^128:ℕ):ℝ)/L ≤ κ ∧
        ∀ᶠ m : ℕ in atTop, ∀ᶠ d : ℕ in atTop, Elementary r q s T L S m d δ e := by
  have he' : 0 < e/8 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),(Scalar.width_zero r q T).eventually_lt_const he']
    with s hs small
  intro κ hκ
  obtain ⟨L,hl,hkl⟩ := Scalar.denominator ((s^128:ℕ):ℝ) hκ
  obtain ⟨S,hS,hks⟩ := Scalar.denominator ((2*r*s^128:ℕ):ℝ) he'
  obtain ⟨δ,hd,cap,pay⟩ := Scalar.tolerance ((r*s^128:ℕ):ℝ) (by positivity) he
  refine ⟨L,S,δ,hl,hS,hd,hkl,?_⟩
  filter_upwards [Scalar.reserve (s^128) L q hq hd] with m large
  filter_upwards [Scalar.row_large q T hq hs] with d fit
  refine ⟨large.1,fit.1,hd,cap,fit.2.1,fit.2.2,large.2.1,large.2.2,pay,?_,?_⟩
  · exact (Scalar.width_eq r q T hs fit.1).trans_le small.le
  rw [sub_sub_cancel,mul_one_div]
  exact hks

#print axioms elementary_choices
end
end Tickets.Deck.Space
