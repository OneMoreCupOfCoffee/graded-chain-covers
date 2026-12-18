import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
Each source has mass one. Each destination v has a whole number d(v)
of slots. A fractional routing implies Hall's inequality on the slots.
The two sides have equal size, so every destination is filled exactly.
-/
namespace Flow
open Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Fintype U] [Fintype V]

abbrev Labels {A : Type} (c : A → ℕ) := Σ a, Fin (c a)

def slots (d : V → ℕ) (p : U → V → ℝ) (u : U) : Finset (Labels d) :=
  univ.filter fun i => 0 < p u i.1

theorem reachable (d : V → ℕ) (p : U → V → ℝ)
    (nn : ∀ u v, 0 ≤ p u v)
    (col : ∀ v, (∑ u, p u v) = (d v : ℝ)) (S : Finset U) (v : V) :
    (∑ u ∈ S, p u v) ≤
      ∑ i : Fin (d v), if (⟨v,i⟩ : Labels d) ∈ S.biUnion (slots d p) then (1:ℝ) else 0 := by
  by_cases active : ∃ u ∈ S, 0 < p u v
  · obtain ⟨a,ha,pos⟩ := active
    have mem (i : Fin (d v)) : (⟨v,i⟩ : Labels d) ∈ S.biUnion (slots d p) :=
      mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,pos⟩⟩
    have le := sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun u _ _ => nn u v)
    simpa only [mem,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,col v]
      using le
  have zero (u : U) (hu : u ∈ S) : p u v = 0 :=
    le_antisymm (le_of_not_gt fun pos => active ⟨u,hu,pos⟩) (nn u v)
  rw [sum_eq_zero zero]
  refine sum_nonneg fun _ _ => ?_
  split <;> simp

theorem slot_hall (d : V → ℕ) (p : U → V → ℝ)
    (nn : ∀ u v, 0 ≤ p u v) (row : ∀ u, ∑ v, p u v = 1)
    (col : ∀ v, (∑ u, p u v) = (d v : ℝ)) (S : Finset U) :
    S.card ≤ (S.biUnion (slots d p)).card := by
  have bound := sum_le_sum (s:=univ) fun v _ => reachable d p nn col S v
  rw [sum_comm,← Fintype.sum_sigma' (fun (v : V) (i : Fin (d v)) =>
    if (⟨v,i⟩ : Labels d) ∈ S.biUnion (slots d p) then (1:ℝ) else 0)] at bound
  simp only [row,Sigma.eta,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    at bound
  exact Nat.cast_le.mp bound

theorem unit_transport (d : V → ℕ) (p : U → V → ℝ)
    (nn : ∀ u v, 0 ≤ p u v) (row : ∀ u, ∑ v, p u v = 1)
    (col : ∀ v, (∑ u, p u v) = (d v : ℝ)) :
    ∃ f : U → V, (∀ u, 0 < p u (f u)) ∧
      ∀ v, (∑ u, if f u = v then (1:ℕ) else 0) = d v := by
  obtain ⟨s,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' (slots d p)).mp
    (slot_hall d p nn row col)
  have size : Fintype.card U = Fintype.card (Labels d) := by
    have eq : (∑ u, ∑ v, p u v) = ∑ v, ∑ u, p u v := sum_comm
    simp only [row,col,sum_const,card_univ,nsmul_eq_mul,mul_one,← Nat.cast_sum] at eq
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Nat.cast_injective (R:=ℝ) eq
  have bij := (Fintype.bijective_iff_injective_and_card s).mpr ⟨inj,size⟩
  refine ⟨fun u => (s u).1,fun u => (mem_filter.mp (mem u)).2,?_⟩
  intro v
  calc
    _ = ∑ i : Labels d, if i.1 = v then (1:ℕ) else 0 :=
      Fintype.sum_equiv (Equiv.ofBijective s bij) _ _ (fun _ => rfl)
    _ = d v := by
      rw [Fintype.sum_sigma,sum_eq_single v]
      · simp
      · intro x _ ne
        simp [ne]
      simp

#print axioms reachable
#print axioms slot_hall
#print axioms unit_transport
end
end Flow
