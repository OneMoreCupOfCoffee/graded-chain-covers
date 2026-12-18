import TagLaw
import LocalFlags

/-! Whole copies of the weak-flag alphabet fix the main term in every
rank sum. The remaining positions use distinct letters. Their total
error is bounded independently of the size and type of the site set. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section

/-- Every letter is represented, with a common discrepancy bound
for all real measurements of the letters. -/
theorem alphabet_blocks {A X : Type} [Fintype A] [Nonempty A] [Fintype X]
    (hx : Fintype.card A ≤ Fintype.card X) :
    ∃ y : X → A, Function.Surjective y ∧
      ∀ f : A → ℝ, |(∑ x, f (y x)) - Fintype.card X * mean f| ≤
        ∑ a, |f a - mean f| := by
  let d := Fintype.card X / Fintype.card A
  let k := Fintype.card X % Fintype.card A
  have hd : 0 < d := Nat.div_pos hx Fintype.card_pos
  have hk : k < Fintype.card A := Nat.mod_lt _ Fintype.card_pos
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card A by rw [Fintype.card_fin]; exact hk.le)
  let e : (Fin d × A) ⊕ Fin k ≃ X := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact Nat.div_add_mod' _ _)
  let h : (Fin d × A) ⊕ Fin k → A := Sum.elim Prod.snd g
  let y := h ∘ e.symm
  have point (t) : y (e t) = h t := by simp [y]
  refine ⟨y,fun a => ⟨e (.inl (⟨0,hd⟩,a)),point _⟩,?_⟩
  intro f
  let v (a) := f a - mean f
  have zero : ∑ a, v a = 0 := by
    have pos : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    rw [show v = (fun a => f a - mean f) from rfl,sum_sub_distrib,sum_const,
      nsmul_eq_mul,card_univ,mean,mul_div_cancel₀ _ pos.ne',sub_self]
  have ex : (∑ x, f (y x)) - Fintype.card X * mean f = ∑ x, v (y x) := by
    simp only [v,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  rw [ex,← e.sum_comp (fun x => v (y x))]
  simp only [point,h,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    zero,sum_const_zero,zero_add]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : (∑ i, |v (g i)|) = ∑ a ∈ univ.image g, |v a| :=
    (sum_image (f:=fun a => |v a|) g.injective.injOn).symm
  rw [eq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)

theorem central_word {P : Type} [PartialOrder P] [BoundedOrder P] [Nontrivial P] [Fintype P]
    {rank : P → ℕ} (strict : StrictMono rank) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      ∃ (ℓ : Fin r → ℤ) (y : X → W r P), StrictMono ℓ ∧
        (∀ j, (∑ i, (rank ((y i).val j):ℤ)) = ℓ j) ∧
        ∀ j, |(ℓ j:ℝ) - Fintype.card X * mean (fun u : W r P => (rank (u.val j):ℝ))| ≤ C := by
  let _ : Nonempty (W r P) := ⟨⟨fun _ => ⊥,monotone_const⟩⟩
  let f (j : Fin r) (u : W r P) := (rank (u.val j):ℝ)
  let T (j : Fin r) := ∑ u, |f j u - mean (f j)|
  have nn (j) : 0 ≤ T j := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ j, T j)+1,add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => nn j) zero_lt_one,
    Fintype.card (W r P),?_⟩
  intro X _ hx
  obtain ⟨y,onto,close⟩ := alphabet_blocks hx
  refine ⟨fun j => ∑ i, (rank ((y i).val j):ℤ),y,?_,fun _ => rfl,?_⟩
  · intro i j lt
    let u : W r P := ⟨fun k => if k < j then ⊥ else ⊤, by
      intro a b h
      by_cases hb : b < j
      · simp only [ite_eq_left hb,ite_eq_left (h.trans_lt hb),le_refl]
      simp only [ite_eq_right hb,le_top]⟩
    have jump : u.val i < u.val j := by
      simp only [u,ite_eq_left lt,lt_self_iff_false,ite_false]
      exact bot_lt_top
    obtain ⟨x,hx⟩ := onto u
    refine sum_lt_sum (fun l _ => Int.ofNat_le.mpr (strict.monotone ((y l).property lt.le)))
      ⟨x,mem_univ _,?_⟩
    rw [hx]
    exact Int.ofNat_lt.mpr (strict jump)
  intro j
  simp only [Int.cast_sum,Int.cast_natCast]
  refine (close (f j)).trans ?_
  exact (single_le_sum (f:=T) (fun a _ => nn a) (mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)

#print axioms alphabet_blocks
#print axioms central_word
end
end Tickets.Deck.Space
