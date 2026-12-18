import BridgeTransport
import Peak
import BridgeSchedule
import TwoSharp
import ScaleScore

/-!
A single signed translation creates two incompatible libraries of
observations. Give the lower layer weight 1+H, the higher 1-H.
Their total cost exceeds two times a fixed fraction of the peak.
-/
namespace History
open Types LocalFlags Finset
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] {r n K t Z L : ℕ}
    {rank : P → ℕ} {j : Fin r} {z : W r P → ℤ} {p : ℤ}
    {h : (Fin r → P) → ℝ} {u v : Fin r → ℕ}

local notation "X" => W r P
local notation "q" => (Fintype.card (W r P) : ℝ)
local notation "μ" => ((n:ℝ)/q)
local notation "H" => onType h (center h μ) (width q K t)
local notation "A" => Shell.shell (ranks rank r) n u K t
local notation "f" => Shell.move z p

theorem widen {c : X → ℕ} (hc : c ∈ A) :
    Shell.close μ (13*K^3*(t:ℝ)) c := by
  intro x
  apply (Shell.centered hc x).trans
  gcongr
  norm_num

theorem compare_pair
    (b : Budget q Z K t μ) (sch : Schedule rank j h z L Z)
    (tr : Shell.Travel (ranks rank r) n u v K t Z L j z p)
    (c : X → ℕ) (hc : c ∈ A) :
    (2+price q K-2*charge q Z K)*(mass c:ℝ) ≤
      (mass c:ℝ)*(1+(H c)*(if p = (t:ℤ) then -1 else 1)) +
      (mass (f c):ℝ)*(1-(H (f c))*(if p = (t:ℤ) then -1 else 1)) := by
  obtain ⟨eq,near,_,pay⟩ := tr.info c hc
  have hy := score_bounds sch.unit b near
  refine gain b (by positivity) pay ?_ ?_
  · split <;> simpa using hy
  · split
    · next e =>
      have up (x) : (f c x:ℝ)-c x = (t:ℝ)*z x := by
        rw [eq x,e,Int.cast_natCast]
      have pos := score_gain b sch.surplus up
      simpa only [mul_neg_one,neg_sub_neg] using pos
    · next ne =>
      have e := tr.sign.resolve_left ne
      have down (x) : (c x:ℝ) - f c x = (t:ℝ)*z x := by
        rw [← neg_sub,eq x,e,Int.cast_neg,Int.cast_natCast,neg_mul,neg_neg]
      simpa only [mul_one] using score_gain b sch.surplus down

variable [BoundedOrder P] [Nontrivial P]

theorem transfer_cost
    (b : Budget q Z K t μ) (sch : Schedule rank j h z L Z)
    (hr : StrictMono rank) (ne : (A).Nonempty)
    (tr : Shell.Travel (ranks rank r) n u v K t Z L j z p) :
    (2+price q K-2*charge q Z K)*(∑ c ∈ A, (mass c:ℝ)) ≤
       2*(twoWidth (totalRank n rank) j : ℝ) := by
  let B := (A).image f
  have one (c) (hc : c ∈ A) : (∑ x, c x) = n ∧ Shell.profile (ranks rank r) c = u ∧
      |H c| ≤ 1 := by
    obtain ⟨sz,prof⟩ := Shell.mem_layer.mp (Shell.mem_shell.mp hc).1
    exact ⟨sz,prof,score_bounds sch.unit b (widen hc)⟩
  have two (d) (hd : d ∈ B) : (∑ x, d x) = n ∧ Shell.profile (ranks rank r) d = v ∧
      |H d| ≤ 1 := by
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    obtain ⟨_,near,lay,_⟩ := tr.info c hc
    obtain ⟨sz,prof⟩ := Shell.mem_layer.mp lay
    exact ⟨sz,prof,score_bounds sch.unit b near⟩
  obtain ⟨c,hc⟩ := ne
  have su : StrictMono u :=
    (one c hc).2.1 ▸ type_strict hr c (Shell.positive b (widen hc))
  have sv : StrictMono v :=
    (two _ (mem_image_of_mem f hc)).2.1 ▸
      type_strict hr (f c) (Shell.positive b (tr.info c hc).2.1)
  rw [mul_sum]
  refine (sum_le_sum (fun a ha => compare_pair b sch tr a ha)).trans ?_
  rw [sum_add_distrib]
  have ht : 0 < (t:ℝ) := by linarith only [b.t1]
  have l : 0 < (L:ℝ) := by exact_mod_cast sch.lpos
  have diff := tr.shift
  by_cases ep : p = (t:ℤ)
  · rw [ep,Int.cast_natCast] at diff
    have e : v j < u j := by
      exact_mod_cast (show (v j:ℝ) < u j by linarith only [diff,mul_pos ht l])
    have bound := pack_two n hr j v u sv su e (fun k hk => (tr.away k hk).symm)
      h sch.mono (center h μ) _ (width_pos b) B A two one
    unfold B at bound
    rw [sum_image tr.inj,add_comm] at bound
    simpa only [ite_eq_left ep,mul_neg_one,sub_neg_eq_add,← sub_eq_add_neg] using bound
  · have neg := tr.sign.resolve_left ep
    rw [neg,Int.cast_neg,Int.cast_natCast,neg_neg] at diff
    have e : u j < v j := by
      exact_mod_cast (show (u j:ℝ) < v j by linarith only [diff,mul_pos ht l])
    have bound := pack_two n hr j u v su sv e tr.away
      h sch.mono (center h μ) _ (width_pos b) A B one two
    unfold B at bound
    rw [sum_image tr.inj] at bound
    simpa only [ite_eq_right ep,mul_one] using bound

#print axioms widen
#print axioms compare_pair
#print axioms transfer_cost
end
end History
