import RowsTail
import ExtraTail
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Choose the rank threshold first. Then the row and covariance costs
decrease as the row count grows. After the row count is fixed, arbitrary
marker count and tolerance can be handled by increasing the marker size. -/
namespace Tickets.Deck.Space
open Filter LocalFlags
open scoped Topology Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P]

private theorem power_top (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun s : ℕ => (s:ℝ)^n) atTop atTop :=
  (tendsto_pow_atTop hn).comp tendsto_natCast_atTop_atTop

private theorem covariance_top :
    Tendsto (fun s : ℕ => ((s^160:ℕ):ℝ) * (1/(s:ℝ)^48)^2) atTop atTop := by
  refine (power_top 64 (by decide)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with s hs
  rw [Nat.cast_pow,div_pow,one_pow,mul_one_div]
  rw [eq_div_iff (by positivity)]
  ring

private theorem count_zero (q : ℝ) :
    Tendsto (fun s : ℕ => ((s^160:ℕ):ℝ) * q * (2*Real.exp 1 / Real.exp s))
      atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 160).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const (q*(2*Real.exp 1))
  rw [zero_mul] at h
  refine h.congr fun s => ?_
  rw [Function.comp_apply,Nat.cast_pow,Real.exp_neg]
  ring

private theorem ordinary_limit (rank : P → ℕ) (r T : ℕ) :
    Tendsto (fun s : ℕ => rowsBill rank r (s^160) T s (1/(s:ℝ)^48) +
      (Fintype.card (W r P):ℝ) * (2*Real.exp 1 / Real.exp s)) atTop
      (𝓝 (rankBill rank r/(T:ℝ)^2)) := by
  let q := (Fintype.card (W r P):ℝ)
  have g := (covariance_top.const_div_atTop (3*(48*Real.exp 1))).const_mul (q^2)
  have u := ((Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop
    (2*Real.exp 1)).const_mul q
  have c : Tendsto (fun _ : ℕ => rankBill rank r/(T:ℝ)^2) atTop
      (𝓝 (rankBill rank r/(T:ℝ)^2)) := tendsto_const_nhds
  simpa only [rowsBill,q,mul_zero,add_zero,Function.comp_apply] using
    (((c.add (count_zero q)).add g).add u)

theorem bills_small (rank : P → ℕ) (r : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ T : ℕ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, (r.choose 2:ℝ)/((s^160:ℕ):ℝ) ≤ a ∧
      ∀ h : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
        rowsBill rank r (s^160) T s (1/(s:ℝ)^48) +
          extraBill (Fintype.card (W r P)) r h m s δ ≤ a := by
  obtain ⟨T,ht,small⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (((power_top 2 (by decide)).const_div_atTop (rankBill rank r)).eventually_lt_const ha)).exists
  refine ⟨T,ht,?_⟩
  have c := ((power_top 160 (by decide)).const_div_atTop (r.choose 2:ℝ)).eventually_lt_const ha
  filter_upwards [c,(ordinary_limit rank r T).eventually_lt_const small] with s hs bound
  refine ⟨by rw [Nat.cast_pow]; exact hs.le,?_⟩
  intro h δ hd
  let q := (Fintype.card (W r P):ℝ)
  have t := ((((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const
    (sq_pos_of_pos hd)).const_div_atTop (q^2)).const_mul q).const_mul ((r:ℝ)*h)
  rw [mul_zero,mul_zero] at t
  filter_upwards [t.eventually_lt_const (sub_pos.mpr bound)] with m hm
  unfold extraBill
  rw [← add_assoc]
  exact (lt_sub_iff_add_lt'.mp hm).le

#print axioms bills_small
end
end Tickets.Deck.Space
