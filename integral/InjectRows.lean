import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-! Split a uniform injection by the first row used. -/
namespace Simultaneous
open Finset
open scoped Classical
noncomputable section
variable {I : Type} {p : ℕ}

private def consRow (U : Finset I) (i : ↥U) (e : Fin p ↪ ↥(U.erase i.val)) :
    Fin (p+1) ↪ ↥U :=
  let tail : Fin p ↪ ↥U :=
    ⟨fun j => ⟨(e j).val,(mem_erase.mp (e j).property).2⟩,
      fun _ _ h => e.injective (Subtype.ext (congrArg (fun t : ↥U => t.val) h))⟩
  ⟨Fin.cons i tail, Fin.cons_injective_of_injective (by
    rintro ⟨j,h⟩
    exact (mem_erase.mp (e j).property).1 (congrArg Subtype.val h)) tail.injective⟩

private def splitRows (U : Finset I) (p : ℕ) :
    (Fin (p+1) ↪ ↥U) ≃ Σ i : ↥U, Fin p ↪ ↥(U.erase i.val) where
  toFun e := ⟨e 0,⟨fun j => ⟨(e j.succ).val, mem_erase.mpr
    ⟨fun h => j.succ_ne_zero <| e.injective (Subtype.ext h),(e j.succ).property⟩⟩,
    fun _ _ h => Fin.succ_injective _ (e.injective (Subtype.ext (congrArg (fun t : ↥(U.erase (e 0).val) => t.val) h)))⟩⟩
  invFun x := consRow U x.1 x.2
  left_inv e := by
    ext j
    exact Fin.cases rfl (fun _ => rfl) j
  right_inv x := by
    rcases x with ⟨i,e⟩
    rfl

def injSum (U : Finset I) (z : Fin p → I → ℝ) : ℝ :=
  ∑ e : Fin p ↪ ↥U, ∏ j, (1+z j (e j).val)

theorem injSum_zero (U : Finset I) (z : Fin 0 → I → ℝ) : injSum U z = 1 := by
  simp [injSum]

theorem injSum_succ (U : Finset I) (z : Fin (p+1) → I → ℝ) :
    injSum U z = ∑ i ∈ U, (1+z 0 i) * injSum (U.erase i) (fun j : Fin p => z j.succ) := by
  rw [injSum,← Equiv.sum_comp (splitRows U p).symm,Fintype.sum_sigma,
      ← Finset.sum_attach U (fun i => (1+z 0 i) * injSum (U.erase i) (fun j : Fin p => z j.succ))]
  refine sum_congr rfl fun i _ => ?_
  rw [injSum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

#print axioms injSum_zero
#print axioms injSum_succ
end
end Simultaneous
