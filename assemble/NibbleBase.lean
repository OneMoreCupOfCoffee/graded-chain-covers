import JointContract
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite incidence data for a proposed direct rounding proof.
The vertex set and edge weights change. The edge inventory stays fixed. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical
variable {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V)
    (S : Finset V) (w : E → ℝ) {s : ℕ} {κ : ℝ}

def deg (v : V) := ∑ i, if v ∈ B i then w i else 0

def pair (u v : V) := ∑ i, if u ∈ B i ∧ v ∈ B i then w i else 0

def load (A : Finset V) := ∑ i, if Disjoint (B i) A then 0 else w i

structure Regular (κ : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  inside : ∀ i, 0 < w i → B i ⊆ S
  unit : ∀ v, deg B w v = if v ∈ S then 1 else 0
  small : ∀ u v, u ≠ v → pair B w u v ≤ κ

def left (X : Finset E) := S \ X.biUnion B

def avg {A : Type} [Fintype A] (μ f : A → ℝ) := ∑ a, μ a * f a

def boost (τ : ℝ) (i : E) := exp (τ * ((B i).card - (1:ℝ)))

def raw (τ : ℝ) (Y : Finset V) (i : E) :=
  if B i ⊆ Y then boost B τ i * w i else 0

def error (Y : Finset V) (a : E → ℝ) (v : V) := deg B a v - (if v ∈ Y then 1 else 0)

theorem avg_const {A : Type} [Fintype A] (μ : A → ℝ) (h : ∑ a, μ a = 1) (x : ℝ) :
    avg μ (fun _ => x) = x := by
  rw [avg,← sum_mul,h,one_mul]

#print axioms avg_const
end Dasef.Nibble
