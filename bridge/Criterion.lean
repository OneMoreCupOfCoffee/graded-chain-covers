import LetterLaw
import Realize
import Projection

/-!
The finite criterion over the actual weak flag alphabet. The two end
cuts test the principal intervals. A third cut tests all intervals.
No prediction about the asymptotic number of chains is a premise.
-/
namespace LocalFlags
open scoped Classical
open Finset
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

def Dual (ρ : P → ℝ) (j : Fin r) (d : W r P → ℝ) : Prop :=
  Affine ρ d ∧ (∑ x, d x) = 0 ∧
    ∀ k, (∑ x, d x * ρ (x.val k)) = if j = k then -1 else 0

def Admits (ρ : P → ℝ) (r : ℕ) : Prop :=
  ∀ j : Fin r, ∃ d : W r P → ℝ, Dual ρ j d ∧ Law j d

variable [BoundedOrder P] [Nontrivial P]

def Tests (ρ : P → ℝ) (r : ℕ) : Prop :=
  (∀ b : P, Pass ρ ⊥ b) ∧ (∀ a : P, Pass ρ a ⊤) ∧
    (3 ≤ r → ∀ a b : P, a ≤ b → Pass ρ a b)

theorem dual_unique (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) : ∃! d : W r P → ℝ, Dual ρ j d := unique_dual ρ step j

theorem local_iff (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) (j : Fin r) {d : W r P → ℝ} (hd : Dual ρ j d) :
    Law j d ↔ Required ρ j := by
  constructor
  · intro law
    apply (flow_iff_required ρ step j).mp
    have e := law.formula hr step hd.1
    have pos := law.positive_energy step
    apply flow_of_scaled j _ ((∑ z, d z ^ 2)/2) (by positivity)
    exact e ▸ law
  · intro test
    obtain ⟨g,aff,law⟩ := realize ρ step j test
    have eq := (dual_unique ρ step j).unique hd (show Dual ρ j g from ⟨aff,law.moments step⟩)
    exact eq.symm ▸ law

theorem criterion (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) : Admits ρ r ↔ Tests ρ r := by
  rw [show Tests ρ r ↔ (∀ j : Fin r, Required ρ j) from (required_iff ρ hr).symm]
  constructor
  · intro all j
    obtain ⟨d,hd,law⟩ := all j
    exact (local_iff ρ step hr j hd).mp law
  · intro all j
    obtain ⟨d,hd,_⟩ := dual_unique ρ step j
    exact ⟨d,hd,(local_iff ρ step hr j hd).mpr (all j)⟩

/-- If the tests fail there is a one-letter score with positive pairing
that is strictly increasing on every legal move at the selected cut. -/
theorem obstruction (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) (fail : ¬ Tests ρ r) :
    ∃ (j : Fin r) (d h : W r P → ℝ), Dual ρ j d ∧
      (∀ x y, Moves j x y → h x < h y) ∧ 0 < ∑ x, h x * d x := by
  have bad : ¬ Admits ρ r := mt (criterion ρ step hr).mp fail
  obtain ⟨j,no⟩ := not_forall.mp bad
  obtain ⟨d,hd,_⟩ := dual_unique ρ step j
  have nl : ¬ Law j d := fun law => no ⟨d,hd,law⟩
  have m : (∑ x, d x * ρ (x.val j)) = -1 := by simpa using hd.2.2 j
  obtain ⟨h,moves,pos⟩ := Flux.separate_law (fun e : Step P j => e.val.1)
      (fun e => e.val.2) d (fun x => ρ (x.val j)) (fun e => step _ _ e.property.2) m nl
  exact ⟨j,d,h,hd,fun x y xy => moves ⟨(x,y),xy⟩,pos⟩

#print axioms dual_unique
#print axioms local_iff
#print axioms criterion
#print axioms obstruction
end LocalFlags
