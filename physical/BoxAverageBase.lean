import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-! Group sites by cut. In each group exactly two possible letters
are counted as active. The charge is the product of the corresponding
normalized binomial upper bounds. -/
namespace BoxAverage
open Finset
open scoped Classical
noncomputable section

variable {X α : Type} [Fintype X] {r : ℕ}

def group (g : X → Fin r) (j : Fin r) : Finset X :=
  univ.filter fun x => g x = j

def active (g : X → Fin r) (lo hi : Fin r → α) (y : X → α) (j : Fin r) : Finset X :=
  (group g j).filter fun x => y x = lo j ∨ y x = hi j

def charge (g : X → Fin r) (lo hi : Fin r → α) (y : X → α) : ℝ :=
  ∏ j, 1 / Real.sqrt (((active g lo hi y j).card:ℝ) + 1)

theorem mem_group (g : X → Fin r) (j : Fin r) (x : X) :
    x ∈ group g j ↔ g x = j := by simp [group]

theorem mem_active (g : X → Fin r) (lo hi : Fin r → α) (y : X → α) (j : Fin r) (x : X) :
    x ∈ active g lo hi y j ↔ g x = j ∧ (y x = lo j ∨ y x = hi j) := by
  simp only [active,mem_filter,mem_group]

#print axioms mem_group
#print axioms mem_active
end
end BoxAverage
