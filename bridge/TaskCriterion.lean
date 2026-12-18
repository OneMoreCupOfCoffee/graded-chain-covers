import NoSplit
import Independent
import Sign

/-!
Disjoint chains are characterized by transitivity of comparability.
There are no primal or dual branching exceptions, regardless of the
number of checkpoints, provided there are at least two.
-/
namespace Tasks
open LocalFlags
def Chains (A : Type) [PartialOrder A] : Prop :=
  Equivalence (fun a b : A => a ≤ b ∨ b ≤ a)

variable {A : Type} [PartialOrder A] [Fintype A] [Nonempty A] {r : ℕ}

omit [Fintype A] [Nonempty A] in
theorem chains_of_forks
    (hm : ∀ x a b : A, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (hs : ∀ x a b : A, x ≤ a → x ≤ b → a ≤ b ∨ b ≤ a) : Chains A := by
  refine ⟨fun a => Or.inl le_rfl,fun h => Or.symm h,?_⟩
  intro a x b ax xb
  rcases ax with ax | xa <;> rcases xb with xb | bx
  · exact Or.inl (ax.trans xb)
  · exact hm x a b ax bx
  · exact hs x a b xa xb
  · exact Or.inr (bx.trans xa)

omit [Nonempty A] in
theorem classification (r : ℕ) : Tests (rank (A := A)) r ↔ Chains A := by
  constructor
  · intro h
    exact chains_of_forks (no_merge h.1) (no_split h.2.1)
  · intro h
    have f := pass (A := A)
      (fun _ _ _ ax bx => h.trans (Or.inl ax) (Or.inr bx))
      (fun _ _ _ xa xb => h.trans (Or.inr xa) (Or.inl xb))
    exact ⟨fun b => f ⊥ b bot_le,fun a => f a ⊤ le_top,fun _ => f⟩

theorem law_iff (hr : 2 ≤ r) : Admits (rank (A := A)) r ↔ Chains A :=
  (criterion rank step hr).trans (classification r)

theorem sign_iff (hr : 2 ≤ r) : Stable (rank (A := A)) r ↔ Chains A :=
  (LocalFlags.sign_iff rank step hr).symm.trans (classification r)

#print axioms chains_of_forks
#print axioms classification
#print axioms law_iff
#print axioms sign_iff
end Tasks
