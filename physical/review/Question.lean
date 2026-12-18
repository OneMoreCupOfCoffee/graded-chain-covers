import TwoHalves
import RatioLimit

/-!
Three finite conclusions and a conditional limit. The last implication
does not assert that the numerical conditions follow from the interval
tests. The numerical conditions include an exceptional rectangle cover.
They require no chain library, random experiment or rounding oracle.
-/
namespace Review
open Finset LocalFlags Reversal FlagWords Tickets Tickets.Deck Tickets.Deck.Space
open scoped Classical
noncomputable section

def fromIntervals : Prop :=
  ∀ {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
    {r : ℕ} (rank : P → ℕ), (∀ x y : P, x ⋖ y → rank y = rank x + 1) → 2 ≤ r →
    Tests (fun x => (rank x:ℝ)) r →
    ∃ A : Deck rank r, ∀ (X β S : Type) [Fintype X] [Fintype β] [Fintype S]
      [Nonempty β] [Nonempty S] (K : ℕ), 0 < K →
      ∀ (b m w : ℕ) (ℓ : Fin r → ℤ),
        Fintype.card β * b + r * (Fintype.card β * (A.D * Fintype.card S)) * m ≤ Fintype.card X →
        ∃ (H : Type) (_hf : Fintype H) (_hg : AddCommGroup H),
          Fintype.card H = Fintype.card β * (A.D * Fintype.card S) ∧
          ∃ B : Space A X β S H K, B.Prepared b m w ℓ

def finiteBound : Prop :=
  ∀ r K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧
  ∀ {P X β S H : Type} [PartialOrder P] [Fintype P] [Fintype X]
    [Fintype β] [Fintype S] [Fintype H] [Nonempty β] [Nonempty S] [AddCommGroup H]
    {rank : P → ℕ} {A : Deck rank r} {B : Space A X β S H K}
    {L b m w : ℕ} {ℓ : Fin r → ℤ} {e : ℝ},
    B.Prepared b m w ℓ → 0 ≤ e → e ≤ 1 →
    r*(2*K) ≤ Fintype.card β → 0 < L → (K:ℝ)/L ≤ κ →
    StrictMono B.level → ∀ y : X → W r P,
    (∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j) →
    (∃ F : Finset (Finset (X → P)), (F.card:ℝ) ≤ (1+ε)*((1+e)*peak rank r X) ∧
      (∀ C ∈ F, Chain C) ∧ ∀ z, B.qualifies L e z → ∃ C ∈ F, ∀ j, transpose z j ∈ C) ∧
    (∃ π : Fin r → Equiv.Perm β, (B.relabel π).Prepared b m w ℓ ∧
      (allCost P X r:ℝ) ≤ (1+ε)*((1+e)*peak rank r X) +
        RowSalt.fraction (Fintype.card β) r * (Fintype.card (W r P):ℝ)^(r*Fintype.card H*m) *
          allCost P B.Rest r + amount ((B.relabel π).leftover L e)) ∧
    RowSalt.fraction (Fintype.card β) r ≤ (r.choose 2:ℝ)/Fintype.card β ∧
    Fintype.card B.Rest = Fintype.card X - r*Fintype.card H*m

def exactBox : Prop :=
  ∀ {X P : Type} [PartialOrder P] [Fintype X] [Fintype P] {r : ℕ}
    (R : Rectangle X P r), R.strict →
    amount R.inside = ∏ j, (R.band j).sites.card.choose (R.band j).peak

/-- One finite witness for the numerical side conditions. -/
inductive Numeric {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ}
    {r : ℕ} (A : Deck rank r) (K : ℕ) (e κ : ℝ) (X : Type) [Fintype X] : Prop
  | mk {β S H : Type} [Fintype β] [Fintype S] [Fintype H]
      [Nonempty β] [Nonempty S] [AddCommGroup H]
      {L b m w : ℕ} {ℓ : Fin r → ℤ} (B : Space A X β S H K)
      (ready : B.Prepared b m w ℓ)
      (slots : r*(2*K) ≤ Fintype.card β) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
      (strict : StrictMono B.level) (y : X → W r P)
      (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = B.level j)
      (marked : 0 < r*Fintype.card H*m) (lower : 0 < peak rank r B.Rest)
      (bound : B.factor m * peak rank r B.Rest ≤ e * peak rank r X)
      (cheap : ∀ π : Fin r → Equiv.Perm β, Localized ((B.relabel π).leftover L e) (e * peak rank r X))

def estimates {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ}
    {r : ℕ} (A : Deck rank r) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1/2 → ∃ K : ℕ, ∀ κ : ℝ, 0 < κ →
    ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X → Numeric A K e κ X

def sufficient : Prop :=
  ∀ {P : Type} [PartialOrder P] [Fintype P] [Nonempty P] {r : ℕ} {rank : P → ℕ}
    (A : Deck rank r), StrictMono rank → estimates A →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      0 < peak rank r X ∧ (peak rank r X : ℝ) ≤ History.minimum r (X → P) ∧
      (History.minimum r (X → P) : ℝ) ≤ allCost P X r ∧
      (allCost P X r : ℝ) ≤ (1+ε)*peak rank r X

def elementary : Prop :=
  (∀ f k : ℕ, (f+1)*(f.choose k)^2 ≤ (2^f)^2) ∧
  ∀ (g : ℕ) (q : ℝ),
    (∑ k ∈ range (g+1), (g.choose k:ℝ)*2^k*(q-2)^(g-k)/((k:ℝ)+1)) =
    (q^(g+1)-(q-2)^(g+1))/(2*((g:ℝ)+1))

def results := fromIntervals ∧ finiteBound ∧ exactBox ∧ sufficient ∧ elementary

end
end Review
