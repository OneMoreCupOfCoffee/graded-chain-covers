import FreezePrice
import Seal

/-! It now suffices to discard a small fraction of unrestricted words
on either of two large pieces. There is no library or cost premise in
the remaining typical-word assertion. -/
namespace Review
open Finset LocalFlags Reversal FlagWords Tickets Tickets.Deck Tickets.Deck.Space
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}

inductive Typical (A : Deck rank r) (K : ℕ) (e κ a : ℝ) (X : Type) [Fintype X] : Prop
  | mk {β S H Y Z : Type} [Fintype β] [Fintype S] [Fintype H] [Fintype Y] [Fintype Z]
      [Nonempty β] [Nonempty S] [AddCommGroup H]
      {L b m w : ℕ} {ℓ : Fin r → ℤ} (B : Space A X β S H K)
      (ready : B.Prepared b m w ℓ)
      (slots : r*(2*K) ≤ Fintype.card β) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
      (strict : StrictMono B.level) (y : X → W r P)
      (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j)
      (marked : 0 < r*Fintype.card H*m)
      (few : 3*(r*Fintype.card H*m) ≤ 2*Fintype.card X)
      (collision : (r.choose 2:ℝ)/Fintype.card β ≤ a)
      (s : X ≃ Y ⊕ Z) (hy : Fintype.card X ≤ 3*Fintype.card Y)
      (hz : Fintype.card X ≤ 3*Fintype.card Z)
      (U : Finset (Y → W r P)) (V : Finset (Z → W r P))
      (hu : rare U a) (hv : rare V a)
      (works : ∀ π : Fin r → Equiv.Perm β, ∀ z : X → W r P,
        (fun i => z (s.symm (.inl i))) ∉ U → (fun i => z (s.symm (.inr i))) ∉ V →
        (B.relabel π).distinctRows z → (B.relabel π).qualifies L e z) :
      Typical A K e κ a X

def typical (A : Deck rank r) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1/2 → ∀ a : ℝ, 0 < a →
    ∃ K : ℕ, ∀ κ : ℝ, 0 < κ → ∃ N : ℕ, ∀ (X : Type) [Fintype X],
      N ≤ Fintype.card X → Typical A K e κ a X

theorem estimates_of_typical [Nonempty P]
    {A : Deck rank r} {c : ℝ} {N : ℕ} (hc : 0 < c)
    (floor : FloorFor rank r c N) (ceil : CeilingFor P r)
    (strict : StrictMono rank) (known : typical A) : estimates A := by
  let : Nonempty (W r P) := ⟨⟨fun _ => Classical.arbitrary P,monotone_const⟩⟩
  intro e he le
  let a := (e/2*c)/(alphaCost P r + 1)
  have hn : 0 ≤ alphaCost P r := by unfold alphaCost; positivity
  have ha : 0 < a := by unfold a; positivity
  have toll : a * alphaCost P r ≤ e/2*c := by
    have eq : a * (alphaCost P r + 1) = e/2*c :=
      div_mul_cancel₀ _ (by positivity : alphaCost P r + 1 ≠ 0)
    linarith
  obtain ⟨K,step⟩ := known e he le a ha
  refine ⟨K,fun κ hk => ?_⟩
  obtain ⟨n,go⟩ := step κ hk
  refine ⟨n + 3*N + 1,?_⟩
  intro X _ large
  obtain ⟨B,h,slots,hl,small,order,y,word,marked,few,collision,s,hy,hz,U,V,hu,hv,works⟩ :=
    go X (by omega)
  have big : Fintype.card X ≤ 3*Fintype.card B.Rest := by rw [h.rest_size]; omega
  have lower : 0 < peak rank r B.Rest := by
    have pos : 0 < (Fintype.card (W r P):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have low := floor B.Rest (by omega)
    by_contra! empty
    rw [Nat.eq_zero_of_le_zero empty,Nat.cast_zero,zero_mul] at low
    exact (mul_pos hc (pow_pos pos _)).not_ge low
  refine Numeric.mk B h slots hl small order y word marked lower
    (collision_rare floor ceil strict h (by omega) (by omega) hc he.le ha.le
      (toll.trans (by nlinarith)) big collision) (fun π => ?_)
  apply localize_rare floor ceil (by omega) (by omega) hc he.le ha.le toll s hy hz U V hu hv
  intro z bad
  by_cases first : (fun i => z (s.symm (.inl i))) ∈ U
  · exact Or.inl first
  exact Or.inr (by_contra fun second => bad.2 (works π z first second bad.1))

#print axioms estimates_of_typical
end
end Review
