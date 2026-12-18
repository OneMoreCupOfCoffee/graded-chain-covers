import InjectRows
import InjectScore
import Mathlib.Analysis.Complex.Exponential

/-!
A finite lower bound for the average product over a uniform injection.
The induction estimates the actual sum over embeddings. Its exponent
incorporates the price of every earlier pair of columns.
-/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {p : ℕ} {S U : Finset I} {f δ a : ℝ}

private theorem tangent {x y : ℝ} : Real.exp x * (y-x+1) ≤ Real.exp y := by
  apply le_trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le)
  rw [← Real.exp_add,show x+(y-x)=y by ring]

private theorem one_step {w v : I → ℝ} {A : ℝ}
    (hw : ∀ i ∈ U, 0 ≤ w i)
    (paid : (U.card:ℝ) ≤ ∑ i ∈ U, w i * (v i - A + 1)) :
    (U.card:ℝ) * Real.exp A ≤ ∑ i ∈ U, w i * Real.exp (v i) := by
  apply le_trans (mul_le_mul_of_nonneg_right paid (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc,mul_comm _ (Real.exp A)]
  exact mul_le_mul_of_nonneg_left tangent (hw i hi)

private theorem descend (z : Fin p → I → ℝ) (sub : U ⊆ S)
    (hS : 0 < (S.card:ℝ)) (enough : (S.card:ℝ)/2 + p ≤ U.card)
    (few : (S.card:ℝ) - U.card + p ≤ S.card * f)
    (hf : 0 ≤ f) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hz : ∀ j, ∀ i ∈ S, |z j i| ≤ δ) (hm : ∀ j, |avg S (z j)| ≤ a) :
    (U.card.descFactorial p : ℝ) * Real.exp (score S U z f δ (a+4*f*δ)) ≤ injSum U z := by
  induction p generalizing U with
  | zero => simp [score,injSum_zero]
  | succ p ih =>
    rw [Nat.cast_succ] at enough few
    have hU : 1 < U.card := by
      have h : (1:ℝ) < U.card := by linarith [show 0 ≤ (p:ℝ) by positivity]
      exact_mod_cast h
    have hu : 0 < U.card := by omega
    let H := a+4*f*δ
    have near (j : Fin (p+1)) : |avg U (z j)| ≤ H := by
      have hh := avg_erase_bound sub hu hf hd (by linarith [show 0 ≤ (p:ℝ) by positivity]) (hz j)
      calc
        _ = |avg S (z j) + (avg U (z j) - avg S (z j))| := by rw [add_comm,sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hm j) hh)
    have w (i : I) (hi : i ∈ U) : 0 ≤ 1 + z 0 i := by
      linarith only [(abs_le.mp (hz 0 i (sub hi))).1,small]
    have hp : (S.card:ℝ)/2 ≤ U.card-1 := by linarith [show 0 ≤ (p:ℝ) by positivity]
    have hs : (S.card:ℝ) - (U.card-1) ≤ S.card*f := by
      linarith [show 0 ≤ (p:ℝ) by positivity]
    have paid := score_payment z sub hU hp hs hf hd small hz near
    let tail := fun j : Fin p => z j.succ
    have step := one_step (U:=U) (A:=score S U z f δ H)
      (w:=fun i => 1+z 0 i) (v:=fun i => score S (U.erase i) tail f δ H) w paid
    have count : U.card.descFactorial (p+1) = U.card * (U.card-1).descFactorial p := by
      have hh := Nat.succ_descFactorial_succ (U.card-1) p
      rw [Nat.sub_add_cancel hu] at hh
      exact hh
    rw [count,Nat.cast_mul,mul_right_comm,injSum_succ]
    refine le_trans (mul_le_mul_of_nonneg_right step (Nat.cast_nonneg _)) ?_
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc,mul_comm (Real.exp _)]
    apply mul_le_mul_of_nonneg_left _ (w i hi)
    have card : ((U.erase i).card:ℝ) = (U.card:ℝ) - 1 := by
      rw [card_erase_of_mem hi,Nat.cast_sub hu,Nat.cast_one]
    have bound := ih tail ((erase_subset i U).trans sub) (by rw [card]; linarith)
      (by rw [card]; linarith) (fun j => hz j.succ) (fun j => hm j.succ)
    rw [card_erase_of_mem hi] at bound
    exact bound

theorem injection_lower (S : Finset I) (z : Fin p → I → ℝ)
    (hS : 0 < S.card) (hp : 2*p ≤ S.card) (hd : 0 ≤ δ) (small : δ ≤ 1/4)
    (hz : ∀ j, ∀ i ∈ S, |z j i| ≤ δ) (hm : ∀ j, |avg S (z j)| ≤ a) :
    let f := (p:ℝ) / S.card
    let H := a+4*f*δ
    Real.exp (score S S z f δ H) ≤
      (∑ e : Fin p ↪ ↥S, ∏ j, (1+z j (e j).val)) / Fintype.card (Fin p ↪ ↥S) := by
  have hS' : 0 < (S.card:ℝ) := by positivity
  have hp' : 2*(p:ℝ) ≤ S.card := by exact_mod_cast hp
  let f := (p:ℝ) / S.card
  have low : (S.card:ℝ) - S.card + p ≤ S.card*f := by
    unfold f
    rw [sub_self,zero_add,mul_div_cancel₀ _ hS'.ne']
  have b := descend z (Subset.refl S) hS' (by linarith) low (by unfold f; positivity) hd small hz hm
  dsimp only
  rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]
  have pos : 0 < S.card.descFactorial p := Nat.descFactorial_pos.mpr (by omega)
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact b

#print axioms tangent
#print axioms one_step
#print axioms descend
#print axioms injection_lower
end
end Simultaneous
