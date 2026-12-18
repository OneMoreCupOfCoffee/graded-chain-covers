import FlagWords
import IntervalLaw
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Cover

/-!
The alphabet is the actual set of weak flags. A cut changes one entry
along a cover, with neighbouring entries and all other coordinates fixed.
-/
namespace LocalFlags
open FlagWords
open scoped Classical
variable {P : Type} [PartialOrder P] [BoundedOrder P] {r : ℕ}
abbrev W (r : ℕ) (P : Type) [PartialOrder P] := WeakFlag r P

def left (j : Fin r) (x : W r P) : P :=
  if h : 0 < j.val then x.val ⟨j.val-1,by omega⟩ else ⊥

def right (j : Fin r) (x : W r P) : P :=
  if h : j.val+1 < r then x.val ⟨j.val+1,h⟩ else ⊤

def Same (j : Fin r) (x y : W r P) : Prop :=
  ∀ k : Fin r, k ≠ j → x.val k = y.val k

def D (ρ : P → ℝ) (j : Fin r) (x : W r P) :=
  ρ (left j x) + ρ (right j x) - 2 * ρ (x.val j)

def Moves (j : Fin r) (x y : W r P) : Prop :=
  Same j x y ∧ x.val j ⋖ y.val j

abbrev Step (P : Type) [PartialOrder P] {r : ℕ} (j : Fin r) :=
  {p : W r P × W r P // Moves j p.1 p.2}

def Affine (ρ : P → ℝ) (d : W r P → ℝ) : Prop :=
  ∃ (a : ℝ) (b : Fin r → ℝ), ∀ x, d x = a + ∑ k, b k * ρ (x.val k)

variable [Fintype P]

def Law (j : Fin r) (d : W r P → ℝ) : Prop :=
  Flux.Law (fun p : Step P j => p.val.1) (fun p => p.val.2) d

def Flow (j : Fin r) (d : W r P → ℝ) : Prop :=
  IntervalLaw.Flow (fun p : Step P j => p.val.1) (fun p => p.val.2) d

abbrev Arc (a b : P) := {p : Set.Icc a b × Set.Icc a b // p.1.val ⋖ p.2.val}

def Pass (ρ : P → ℝ) (a b : P) : Prop :=
  IntervalLaw.Flow (fun p : Arc a b => p.val.1) (fun p => p.val.2)
    (fun x => ρ a + ρ b - 2 * ρ x.val)

def Required (ρ : P → ℝ) (j : Fin r) : Prop :=
  ∀ x : W r P, Pass ρ (left j x) (right j x)

omit [Fintype P] in
theorem bounds (j : Fin r) (x : W r P) : left j x ≤ x.val j ∧ x.val j ≤ right j x := by
  constructor
  · unfold left
    split
    · exact x.property (by change j.val - 1 ≤ j.val; omega)
    · exact bot_le
  · unfold right
    split
    · exact x.property (by change j.val ≤ j.val + 1; omega)
    · exact le_top

omit [Fintype P] in
theorem same_bounds (j : Fin r) (x y : W r P) (h : Same j x y) :
    left j x = left j y ∧ right j x = right j y := by
  constructor
  · unfold left
    split
    · apply h; intro e; have := congrArg Fin.val e; simp only at this; omega
    · rfl
  · unfold right
    split
    · apply h; intro e; have := congrArg Fin.val e; simp only at this; omega
    · rfl

#print axioms bounds
#print axioms same_bounds
end LocalFlags
