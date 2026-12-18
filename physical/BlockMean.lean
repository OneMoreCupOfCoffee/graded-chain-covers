import TagLaw
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential

/-! Unconditional uniform words on a finite alphabet. Independence of
functions of disjoint blocks follows by exchanging one block between
two copies. No enumeration of word profiles is involved. -/
namespace BlockMean
open Finset Reversal
open scoped Classical
noncomputable section
variable {X A I : Type} [Fintype X] [Fintype A]

def Depends (s : Finset X) (f : (X → A) → ℝ) :=
  ∀ y z, (∀ i ∈ s, y i = z i) → f y = f z

theorem add (f g : A → ℝ) : mean (fun y => f y + g y) = mean f + mean g := by
  rw [mean,sum_add_distrib,add_div]; rfl

theorem sub (f g : A → ℝ) : mean (fun y => f y - g y) = mean f - mean g := by
  rw [mean,sum_sub_distrib,sub_div]; rfl

theorem div (f : A → ℝ) (a : ℝ) : mean (fun y => f y/a) = mean f / a := by
  rw [mean,← sum_div,mean,div_right_comm]

theorem sums (s : Finset I) (f : I → A → ℝ) :
    mean (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, mean (f i) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem reorder {Y : Type} [Fintype Y] (e : A ≃ Y) (f : Y → ℝ) :
    mean (fun y => f (e y)) = mean f := by
  rw [mean,mean,Fintype.card_congr e,Equiv.sum_comp e]

theorem independent [Nonempty A] {s t : Finset X} {f g : (X → A) → ℝ}
    (apart : Disjoint s t) (hf : Depends s f) (hg : Depends t g) :
    mean (fun y => f y * g y) = mean f * mean g := by
  let mix (w : (X → A) × (X → A)) :=
    (fun i => if i ∈ s then w.1 i else w.2 i, fun i => if i ∈ s then w.2 i else w.1 i)
  have back : Function.Involutive mix := by
    intro w
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [mix,h]
  let e := back.toPerm
  let h (w : (X → A) × (X → A)) := f w.1 * g w.1
  have identity : (fun w => h (e w)) = fun w => f w.1 * g w.2 := by
    funext w
    have l : f (mix w).1 = f w.1 := hf _ _ (fun i hi => ite_eq_left hi)
    have r : g (mix w).1 = g w.2 := hg _ _ (fun i hi => ite_eq_right (disjoint_right.mp apart hi))
    exact congrArg₂ (· * ·) l r
  calc
    _ = mean h := by
      rw [show h = fun w => f w.1 * g w.1 from rfl,
        mean_pair (fun a (_ : X → A) => f a * g a)]
      simp only [mean_const]
    _ = mean (fun w => f w.1 * g w.2) := (reorder e h).symm.trans (congrArg mean identity)
    _ = _ := by
      rw [mean_pair (fun a b => f a * g b)]
      simp only [mean_scale]
      unfold mean
      rw [← sum_mul,div_mul_eq_mul_div]

theorem at_site [Nonempty A] (i : X) (f : A → ℝ) :
    mean (fun y : X → A => f (y i)) = mean f := by
  let g (j : X) (a : A) := if j = i then f a else 1
  have l (y : X → A) : (∏ j, g j (y j)) = f (y i) := by simp [g]
  have r (j : X) : mean (g j) = if j = i then mean f else 1 := by
    by_cases h : j = i <;> simp [g,h,mean_const]
  simpa only [l,r,prod_ite_eq',mem_univ,ite_true] using mean_product g

theorem independent_sites [Nonempty A] {i j : X} (h : i ≠ j) (f g : A → ℝ) :
    mean (fun y : X → A => f (y i) * g (y j)) = mean f * mean g := by
  rw [← at_site i f,← at_site j g]
  exact independent (s:={i}) (t:={j}) (by simp [h])
    (fun y z eq => congrArg f (eq i (mem_singleton_self _)))
    (fun y z eq => congrArg g (eq j (mem_singleton_self _)))

def prob (p : A → Prop) : ℝ := ((univ.filter p).card:ℝ) / Fintype.card A

def delta (a u : A) : ℝ := (if u = a then 1 else 0) - 1/(Fintype.card A:ℝ)

def score (s : Finset X) (a : A) (y : X → A) :=
  (∑ i ∈ s, delta a (y i)) / Real.sqrt (s.card:ℝ)

theorem centered (a : A) : mean (delta a) = 0 := by
  simp only [mean,delta,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul]
  have h : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨a⟩)
  rw [mul_one_div,div_self h.ne',sub_self,zero_div]

#print axioms centered
#print axioms add
#print axioms sub
#print axioms div
#print axioms sums
#print axioms reorder
#print axioms independent
#print axioms at_site
#print axioms independent_sites
end
end BlockMean
