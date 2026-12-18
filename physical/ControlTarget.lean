import WordTests
import Qualify

/-! Uniform deterministic estimates that remain after the counting,
rounding and concentration steps. A word satisfying the global tests
has already decoded into the box with distinct current rows. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Filter
open scoped Classical
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}

def SoundAt (A : Deck rank r) (s T L S m d : ℕ) (C e δ : ℝ) : Prop :=
  ∀ (X β J H : Type) [Fintype X] [Fintype β] [Fintype J] [Fintype H]
    [Nonempty β] [Nonempty J] [AddCommGroup H],
    Fintype.card β = s^160 → Fintype.card J = S →
    ∀ (B : Space A X β J H (s^128)) (ℓ : Fin r → ℤ),
      B.Prepared ((s^48*d)^2) m (2*T*d) ℓ →
      Fintype.card X - s^160 * (s^48*d)^2 ≤ (s^48*d)^2 →
      (∀ j, |(B.level j:ℝ) - Fintype.card X * mean (observable rank j)| ≤ C) →
      ∀ z, B.globalOK T s (1/(s:ℝ)^48) δ z → B.inBox z → B.distinctRows z →
        B.qualifies L e z

def deterministic (A : Deck rank r) : Prop :=
  ∀ e C : ℝ, 0 < e → e ≤ 1/2 → 0 < C → ∀ T : ℕ, 0 < T →
    ∀ᶠ s : ℕ in atTop, ∀ κ : ℝ, 0 < κ →
      ∃ (L S : ℕ) (δ : ℝ), 0 < L ∧ 0 < S ∧ 0 < δ ∧ ((s^128:ℕ):ℝ)/L ≤ κ ∧
        ∀ᶠ m : ℕ in atTop, ∀ᶠ d : ℕ in atTop, SoundAt A s T L S m d C e δ

theorem row_room {s : ℕ} (hs : 12 ≤ s) (hr : 2*r ≤ s) :
    12 ≤ s^160 ∧ r*(2*s^128) ≤ s^160 := by
  have le : s ≤ s^32 := Nat.le_self_pow (by decide) _
  refine ⟨hs.trans (Nat.le_self_pow (by decide) _),?_⟩
  rw [← Nat.mul_assoc,Nat.mul_comm r 2,show 160 = 32 + 128 by rfl,pow_add]
  exact Nat.mul_le_mul_right _ (hr.trans le)

#print axioms row_room
end
end Tickets.Deck.Space
