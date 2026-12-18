import DeckGrid
import Mathlib.Algebra.Group.Units.Equiv

/-!
One cyclic shift at each cut suffices. For fixed original row names,
the possible vectors of shifts correspond bijectively to all vectors
of resulting row names. The exact fraction of collisions is independent
of the original vector, even if all its entries are equal.
-/
namespace Reversal.RowSalt
open Finset
open scoped Classical
noncomputable section
variable {β : Type} [Fintype β] [Nonempty β] {r : ℕ}

def turn (u : β) : Equiv.Perm β :=
  let e := Fintype.equivFin β
  e.trans ((Equiv.addLeft (e u)).trans e.symm)

theorem turn_swap (u v : β) : turn u v = turn v u := by
  let e := Fintype.equivFin β
  change e.symm (e u + e v) = e.symm (e v + e u)
  rw [add_comm]

def rename (s : Fin r → β) : Fin r → Equiv.Perm β := fun j => turn (s j)

theorem count (x : Fin r → β) :
    (univ.filter (fun s : Fin r → β => ¬ Function.Injective (fun j => rename s j (x j)))).card =
      Fintype.card β ^ r - (Fintype.card β).descFactorial r := by
  let e : Equiv.Perm (Fin r → β) := Equiv.piCongrRight (fun j => turn (x j))
  have point (s : Fin r → β) : (fun j => rename s j (x j)) = e s :=
    funext fun j => turn_swap _ _
  have same : (univ.filter (fun s : Fin r → β =>
      ¬ Function.Injective (fun j => rename s j (x j)))).card =
      (univ.filter (fun v : Fin r → β => ¬ Function.Injective v)).card := by
    apply card_equiv e
    intro s
    simp only [mem_filter,mem_univ,point]
  rw [same,← Fintype.card_subtype,Fintype.card_subtype_compl Function.Injective,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) β),
    Fintype.card_embedding_eq,Fintype.card_fun,Fintype.card_fin]

/-- Adding a cut creates at most r new opportunities for a collision. -/
theorem pairs (n r : ℕ) :
    n * (n^r - n.descFactorial r) ≤ n^r * r.choose 2 := by
  have aux (k : ℕ) : n * n^k ≤ n * n.descFactorial k + n^k * k.choose 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have inc : n * n.descFactorial k ≤
          (n-k)*n.descFactorial k + k*n^k := by
        refine (Nat.mul_le_mul_right _ (show n ≤ n-k+k by omega)).trans ?_
        rw [Nat.add_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.descFactorial_le_pow n k)) _
      calc
        n * n^(k+1) = n * (n * n^k) := by ring
        _ ≤ n * (n * n.descFactorial k + n^k * k.choose 2) := Nat.mul_le_mul_left _ ih
        _ ≤ n * ((n-k)*n.descFactorial k + k*n^k + n^k * k.choose 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right inc _)
        _ = n * n.descFactorial (k+1) + n^(k+1) * (k+1).choose 2 := by
          rw [Nat.descFactorial_succ,Nat.choose_succ_succ',Nat.choose_one_right]
          ring
  rw [Nat.mul_sub]
  have := aux r
  omega

def fraction (n r : ℕ) := ((n^r - n.descFactorial r : ℕ) : ℝ) / (n:ℝ)^r

theorem fraction_le {n : ℕ} (pos : 0 < n) (r : ℕ) :
    fraction n r ≤ (r.choose 2:ℝ) / n := by
  have h : (0:ℝ) < n := Nat.cast_pos.mpr pos
  rw [fraction,div_le_div_iff₀ (pow_pos h _) h,mul_comm,mul_comm (r.choose 2:ℝ)]
  exact_mod_cast pairs n r

theorem coarse {n : ℕ} (pos : 0 < n) (r : ℕ) :
    fraction n r ≤ (r:ℝ)^2 / n := by
  apply (fraction_le pos r).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : r.choose 2 ≤ r^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left r (Nat.sub_le _ _))
  exact_mod_cast h

#print axioms turn_swap
#print axioms count
#print axioms pairs
#print axioms fraction_le
#print axioms coarse
end
end Reversal.RowSalt
