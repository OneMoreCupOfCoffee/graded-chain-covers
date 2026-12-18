import UniformCost
import PeakMoment
import Mathlib.Order.Interval.Finset.Nat

/-! A fixed positive fraction of weak words have rank sums close enough
to their means to force strict flags. Count their possible profiles
and charge each to the actual largest strict layer on the given sites. -/
namespace Tickets.Deck.Space
open Finset LocalFlags
open scoped Classical
noncomputable section

namespace ProfileCount
variable {r : ℕ} {P X : Type} [PartialOrder P] [Fintype P] [Fintype X]

theorem short_set (s : Finset ℕ) (D : ℝ) (pos : 0 ≤ D)
    (span : ∀ a ∈ s, ∀ b ∈ s, (b:ℝ) - a ≤ 2*D) :
    (s.card:ℝ) ≤ 2*D+1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero]
    positivity
  have sub : s ⊆ Icc (s.min' h) (s.max' h) :=
    fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have less := card_le_card sub
  rw [Nat.card_Icc] at less
  have le := le_max' s _ (min'_mem s h)
  have a : s.card + s.min' h ≤ s.max' h + 1 := by omega
  have b : (s.card:ℝ) + s.min' h ≤ (s.max' h:ℝ) + 1 := by exact_mod_cast a
  linarith only [b,span _ (min'_mem s h) _ (max'_mem s h)]

theorem box_card (F : Finset (Fin r → ℕ)) (D : ℝ) (pos : 0 ≤ D)
    (span : ∀ a ∈ F, ∀ b ∈ F, ∀ j, (b j:ℝ) - a j ≤ 2*D) :
    (F.card:ℝ) ≤ (2*D+1)^r := by
  let V (j : Fin r) := F.image fun a => a j
  have bound (j : Fin r) : ((V j).card:ℝ) ≤ 2*D+1 := by
    apply short_set _ _ pos
    intro a ha b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    exact span u hu v hv j
  let φ : ↥F → ∀ j, ↥(V j) := fun u j => ⟨u.val j,mem_image_of_mem _ u.property⟩
  have inj : Function.Injective φ := by
    intro u v h
    exact Subtype.ext (funext fun j => congrArg Subtype.val (congrFun h j))
  have a := Fintype.card_le_of_injective φ inj
  rw [Fintype.card_coe,Fintype.card_pi] at a
  apply (Nat.cast_le (α:=ℝ) |>.mpr a).trans
  rw [Nat.cast_prod]
  simpa only [Fintype.card_coe,prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod₀ (s:=univ) (fun j _ => Nat.cast_nonneg (α:=ℝ) (V j).card) (fun j _ => bound j)

def mass (rank : P → ℕ) (j : Fin r) : ℕ := ∑ a : W r P, rank (a.val j)
def delta (rank : P → ℕ) (j : Fin r) (a : W r P) : ℝ :=
  Fintype.card (W r P) * (rank (a.val j):ℝ) - mass rank j
def line (rank : P → ℕ) (y : X → W r P) (j : Fin r) : ℕ := total rank (transpose y j)

theorem centered (rank : P → ℕ) (j : Fin r) : ∑ a, delta rank j a = 0 := by
  simp only [delta,mass,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_sum,sub_self]

theorem expand (rank : P → ℕ) (j : Fin r) (y : X → W r P) :
    ∑ x, delta rank j (y x) = Fintype.card (W r P) * (line rank y j:ℝ) -
        Fintype.card X * (mass rank j:ℝ) := by
  simp only [delta,line,total,transpose,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    nsmul_eq_mul,Nat.cast_sum]

theorem mass_gap [BoundedOrder P] [Nontrivial P] {rank : P → ℕ}
    (hr : StrictMono rank) {i j : Fin r} (hij : i < j) :
    (mass rank i:ℝ) + 1 ≤ mass rank j := by
  let y : W r P := ⟨fun k => if k < j then ⊥ else ⊤, by
    intro a b h
    by_cases hb : b < j
    · simp only [ite_eq_left hb, ite_eq_left (h.trans_lt hb), le_refl]
    · simp only [ite_eq_right hb, le_top]⟩
  have jump : y.val i < y.val j := by
    simp only [y, ite_eq_left hij, lt_self_iff_false, ite_false]
    exact bot_lt_top
  have h : mass rank i < mass rank j :=
    sum_lt_sum (fun a _ => hr.monotone (a.property hij.le)) ⟨y,mem_univ _,hr jump⟩
  exact_mod_cast Nat.succ_le_of_lt h

theorem charge (rank : P → ℕ) (G : Finset (X → W r P))
    (strict : ∀ y ∈ G, StrictMono (line rank y)) :
    G.card ≤ (G.image (line rank)).card * peak rank r X := by
  have maps : ∀ y ∈ G, line rank y ∈ G.image (line rank) :=
    fun _ hy => mem_image_of_mem (line rank) hy
  have one (a : Fin r → ℕ) :
      (G.filter fun y => line rank y = a).card ≤ peak rank r X := by
    refine le_trans ?_ (History.layer_le (total (X:=X) rank) a)
    refine card_le_card_of_injOn transpose ?_ transpose_injective.injOn
    intro y hy
    obtain ⟨hm,eq⟩ := mem_filter.mp hy
    refine History.mem_layer.mpr ⟨?_,fun j => congrFun eq j⟩
    intro i j lt
    refine lt_of_le_of_ne (fun x => (y x).property lt.le) ?_
    intro bad
    exact (strict y hm lt).ne (congrArg (total rank) bad)
  rw [card_eq_sum_card_fiberwise maps]
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s := G.image (line rank)) (fun a _ => one a)

#print axioms short_set
#print axioms box_card
#print axioms centered
#print axioms expand
#print axioms mass_gap
#print axioms charge
end ProfileCount

open ProfileCount

theorem peak_lower {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
    {r : ℕ} {rank : P → ℕ} (hr : StrictMono rank) (_hr2 : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      c * (Fintype.card (W r P):ℝ)^(Fintype.card X) ≤
        (peak rank r X:ℝ) * (Real.sqrt (Fintype.card X))^r := by
  let C := PeakMoment.scale (delta (r:=r) rank)
  have cp : 0 < C := PeakMoment.scale_pos _
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*C)^2)
  refine ⟨1/(2*(2*C+1)^r),by positivity,N,?_⟩
  intro X _ hx
  let t := Real.sqrt (Fintype.card X)
  let D := C*t
  let q : ℝ := Fintype.card (W r P)
  have hq : 1 ≤ q := by
    let _ : Nonempty (W r P) := ⟨⟨fun _ => ⊥,monotone_const⟩⟩
    unfold q
    exact_mod_cast (show 1 ≤ Fintype.card (W r P) from Fintype.card_pos)
  have large : (2*C)^2 < (Fintype.card X:ℝ) := hN.trans_le (Nat.cast_le.mpr hx)
  have pos : 0 < (Fintype.card X:ℝ) := (sq_nonneg _).trans_lt large
  have hn : 0 < Fintype.card X := by exact_mod_cast pos
  have ht : 0 < t := Real.sqrt_pos.mpr pos
  have tp : 1 ≤ t := by
    exact Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Fintype.card X from hn))
  have eq : t^2 = Fintype.card X := Real.sq_sqrt pos.le
  have gap : 2*D < (Fintype.card X:ℝ) := by
    have a : 2*C < t := lt_of_mul_self_lt_mul_self₀ ht.le (by rw [← sq,← sq,eq]; exact large)
    rw [← eq,sq]
    unfold D
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right a ht
  obtain ⟨G,big,near⟩ := PeakMoment.near_mass X hn (delta (r:=r) rank) (ProfileCount.centered rank)
  have dev (y) (hy : y ∈ G) (j) :
      |q * (line rank y j:ℝ) - Fintype.card X * (mass rank j:ℝ)| ≤ D := by
    rw [show q = (Fintype.card (W r P):ℝ) from rfl,← ProfileCount.expand]
    exact near y hy j
  have inc : ∀ y ∈ G, StrictMono (line rank y) := by
    intro y hy i j ij
    by_contra! rev
    have a := mul_le_mul_of_nonneg_left (mass_gap hr ij) pos.le
    have b := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr rev)
      (show 0 ≤ q by linarith only [hq])
    linarith only [a,b,gap,(abs_le.mp (dev y hy i)).2,(abs_le.mp (dev y hy j)).1]
  have spread : ((G.image (line rank)).card:ℝ) ≤ (2*D+1)^r := by
    refine box_card _ _ (mul_nonneg cp.le ht.le) ?_
    intro a ha b hb j
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    have dpos : 0 ≤ D := mul_nonneg cp.le ht.le
    by_contra! rev
    have lo := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ (line rank z j:ℝ) - line rank y j by linarith only [dpos,rev])
    linarith only [lo,rev,(abs_le.mp (dev y hy j)).1,(abs_le.mp (dev z hz j)).2]
  have paid : (G.card:ℝ) ≤ ((G.image (line rank)).card:ℝ) * (peak rank r X:ℝ) := by
    exact_mod_cast charge rank G inc
  have small : 2*D+1 ≤ (2*C+1)*t := by
    unfold D
    linarith only [tp]
  rw [Fintype.card_fun,Nat.cast_pow] at big
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  refine big.trans (mul_le_mul_of_nonneg_left
    (paid.trans (mul_le_mul_of_nonneg_right
      (spread.trans (pow_le_pow_left₀ (by unfold D; positivity) small _)) (Nat.cast_nonneg _))) 
    (by norm_num : (0:ℝ) ≤ 2) |>.trans_eq ?_)
  rw [mul_pow]
  unfold t
  ring

#print axioms peak_lower
end
end Tickets.Deck.Space
