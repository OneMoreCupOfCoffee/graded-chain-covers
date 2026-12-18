import LocalFlags

/-!
The intervals that can occur at a single cut are exactly the principal
intervals at the ends, with every interval available at an interior cut.
The last lemma also gives a legal move for each coordinate of a weak flag.
-/
namespace LocalFlags
variable {P : Type} [PartialOrder P] [BoundedOrder P] [Fintype P] {r : ℕ}

omit [BoundedOrder P] [Fintype P] in
private def twoValues (r c : ℕ) (a b : P) (h : a ≤ b) : W r P :=
  ⟨fun i => if i.val < c then a else b, by
    intro i j hij
    change i.val ≤ j.val at hij
    dsimp
    split <;> split <;> first | exact le_rfl | exact h | omega⟩

theorem required_iff (ρ : P → ℝ) (hr : 2 ≤ r) :
    (∀ j : Fin r, Required ρ j) ↔
    (∀ b : P, Pass ρ ⊥ b) ∧ (∀ a : P, Pass ρ a ⊤) ∧
    (3 ≤ r → ∀ a b : P, a ≤ b → Pass ρ a b) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro b
      have e := h ⟨0, by omega⟩ ⟨fun _ => b, monotone_const⟩
      simpa [left, right, show 1 < r by omega] using e
    · intro a
      have e := h ⟨r-1, by omega⟩ ⟨fun _ => a, monotone_const⟩
      simpa [left, right, show 0 < r-1 by omega, show ¬ r-1+1 < r by omega] using e
    · intro h3 a b hab
      have e := h ⟨1, by omega⟩ (twoValues r 1 a b hab)
      simpa [left, right, twoValues, show 2 < r by omega] using e
  · rintro ⟨lo, hi, mid⟩ j x
    by_cases l : 0 < j.val
    · by_cases u : j.val+1 < r
      · exact mid (by omega) _ _ ((bounds j x).1.trans (bounds j x).2)
      · simpa [right, u] using hi (left j x)
    · simpa [left, l] using lo (right j x)

theorem exists_change (j : Fin r) [Nontrivial P] :
    ∃ x y : W r P, Moves j x y := by
  obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedLT (a := (⊥ : P))
    (not_isMax_iff.mpr ⟨⊤, bot_lt_top⟩)
  refine ⟨twoValues r (j.val+1) ⊥ b bot_le, twoValues r j.val ⊥ b bot_le, ?_, ?_⟩
  · intro k hk
    have ne : k.val ≠ j.val := fun e => hk (Fin.ext e)
    simp only [twoValues, show k.val < j.val + 1 ↔ k.val < j.val by omega]
  · simpa [twoValues] using hb

#print axioms required_iff
#print axioms exists_change
end LocalFlags
