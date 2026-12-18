import CoverScale

/-! Translating exceptional fractions into fees. The same comparison
works for the collision term, where the frozen sites are all markers. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section

variable {P X Y Z : Type} [PartialOrder P] [Fintype P] [Fintype X] [Fintype Y] [Fintype Z]
  {r N : ℕ} {rank : P → ℕ} {c a e : ℝ}

private theorem exchange {u v : ℝ} {d f : ℕ}
    (floor : FloorFor rank r c N) (large : N ≤ Fintype.card X)
    (pos : 0 < Fintype.card X) (hc : 0 < c)
    (he : 0 ≤ e) (ha : 0 ≤ a) (toll : a * alphaCost P r ≤ e * c)
    (sizes : Fintype.card X = d + f)
    (low : 0 ≤ v)
    (price : v * Real.sqrt (Fintype.card X:ℝ)^r ≤ alphaCost P r * (Fintype.card (W r P):ℝ)^f)
    (small : u ≤ a * (Fintype.card (W r P):ℝ)^d) :
    u * v ≤ e * peak rank r X := by
  let q : ℝ := Fintype.card (W r P)
  let R := Real.sqrt (Fintype.card X:ℝ)^r
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have hR : 0 < R := pow_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr pos)) _
  have compare := floor X large
  apply le_of_mul_le_mul_right _ (show 0 < c*R from mul_pos hc hR)
  calc
    _ ≤ (a*q^d)*v*(c*R) := by gcongr
    _ = (a*q^d*c)*(v*R) := by ring
    _ ≤ (a*q^d*c)*(alphaCost P r * q^f) :=
      mul_le_mul_of_nonneg_left price (by positivity)
    _ = (a*alphaCost P r)*(c*q^Fintype.card X) := by rw [sizes,pow_add]; ring
    _ ≤ (e*c)*((peak rank r X:ℝ)*R) :=
      mul_le_mul toll compare (by positivity) (by positivity)
    _ = _ := by ring

def rare {Y : Type} [Fintype Y] (U : Finset (Y → W r P)) (a : ℝ) :=
  (U.card:ℝ) ≤ a * (Fintype.card (W r P):ℝ)^Fintype.card Y

theorem localize_rare (floor : FloorFor rank r c N) (ceil : CeilingFor P r)
    (large : N ≤ Fintype.card X) (pos : 0 < Fintype.card X) (hc : 0 < c)
    (he : 0 ≤ e) (ha : 0 ≤ a) (toll : a * alphaCost P r ≤ e/2*c)
    (s : X ≃ Y ⊕ Z)
    (hy : Fintype.card X ≤ 3*Fintype.card Y) (hz : Fintype.card X ≤ 3*Fintype.card Z)
    (U : Finset (Y → W r P)) (V : Finset (Z → W r P))
    (hu : rare U a) (hv : rare V a)
    (R : (X → W r P) → Prop)
    (bad : ∀ z, R z → (fun i => z (s.symm (.inl i))) ∈ U ∨
      (fun i => z (s.symm (.inr i))) ∈ V) :
    Localized R (e * peak rank r X) := by
  obtain ⟨C,coverC,paidC⟩ := ceil Y _ hy
  obtain ⟨D,coverD,paidD⟩ := ceil Z _ hz
  have sz := (Fintype.card_congr s).trans Fintype.card_sum
  refine ⟨Y,Z,s,U,V,C,D,coverC,coverD,bad,?_⟩
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  refine le_trans (add_le_add (exchange floor large pos hc (by positivity) ha toll
    sz (Nat.cast_nonneg _) paidD hu) (exchange floor large pos hc (by positivity) ha toll
    (sz.trans (Nat.add_comm _ _)) (Nat.cast_nonneg _) paidC hv)) ?_
  exact le_of_eq (by ring)

variable {β S H : Type} [Fintype β] [Fintype S] [Fintype H] [Nonempty β] [Nonempty S]
    [AddCommGroup H] {K b m w : ℕ} {A : Deck rank r} {B : Space A X β S H K} {ℓ : Fin r → ℤ}

theorem collision_rare [Nonempty P] (floor : FloorFor rank r c N) (ceil : CeilingFor P r)
    (strict : StrictMono rank) (h : B.Prepared b m w ℓ)
    (large : N ≤ Fintype.card X) (pos : 0 < Fintype.card X) (hc : 0 < c)
    (he : 0 ≤ e) (ha : 0 ≤ a) (toll : a * alphaCost P r ≤ e*c)
    (fat : Fintype.card X ≤ 3*Fintype.card B.Rest)
    (rarely : (r.choose 2:ℝ) / Fintype.card β ≤ a) :
    B.factor m * peak rank r B.Rest ≤ e * peak rank r X := by
  obtain ⟨C,cover,paid⟩ := ceil B.Rest _ fat
  have upper := peak_below strict C cover
  have sz := Fintype.card_congr B.splitSites
  rw [Fintype.card_sum,h.marked_size] at sz
  unfold factor
  exact exchange floor large pos hc he ha toll sz (Nat.cast_nonneg _)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr upper) (by positivity)).trans paid)
    (mul_le_mul_of_nonneg_right ((RowSalt.fraction_le Fintype.card_pos r).trans rarely)
      (by positivity))

#print axioms localize_rare
#print axioms collision_rare
end
end Tickets.Deck.Space
