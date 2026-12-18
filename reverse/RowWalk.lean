import HashWalk
import Mathlib.Data.Fintype.BigOperators

/-!
Combine visits to the same physical marker row before reconstructing
the anchor. Each reversed visit contributes the negative of its
forward displacement.
-/
namespace Reversal.Walk
open Finset
open scoped Classical
noncomputable section
variable {G : Type} [AddCommGroup G] [Fintype G] {K : ℕ} {t : ℤ}

def visits (α : ℤ → G) (t : ℤ) (m : G) : ℕ :=
  ((range t.natAbs).filter fun n => markerRow α t n = m).card

theorem grouped {H : Type} [AddCommMonoid H] (α : ℤ → G) (t : ℤ) (f : G → H) :
    (∑ m, visits α t m • f m) = ∑ n ∈ range t.natAbs, f (markerRow α t n) := by
  have part := sum_fiberwise_of_maps_to (s:=range t.natAbs) (t:=univ)
    (g:=markerRow α t) (fun _ _ => mem_univ _) (fun n => f (markerRow α t n))
  rw [← part]
  refine sum_congr rfl fun m _ => ?_
  unfold visits
  rw [← sum_const]
  exact sum_congr rfl fun _ eq => (congrArg f (mem_filter.mp eq).2).symm

theorem visits_total (α : ℤ → G) (t : ℤ) :
    (∑ m, visits α t m) = t.natAbs := by
  simpa only [nsmul_eq_mul,Nat.cast_id,mul_one,sum_const,card_range] using
    grouped α t (fun _ => (1:ℕ))

omit [Fintype G] in
theorem visits_bound (α : ℤ → G) (ht : t ∈ bands K) (m : G) :
    visits α t m ≤ K := by
  unfold visits
  exact (card_filter_le _ _).trans (by rw [card_range]; exact (marker_count ht).1)

theorem all_visits {J : Type} [Fintype J] (α : J → ℤ → G) (t : J → ℤ)
    (ht : ∀ j, t j ∈ bands K) :
    (∑ m : J × G, visits (α m.1) (t m.1) m.2) ≤ Fintype.card J * K := by
  rw [Fintype.sum_prod_type]
  simp_rw [visits_total]
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
    (sum_le_sum (s:=univ) (fun j _ => (marker_count (ht j)).1))

/-- Price a reconstructed starting word by adding the opposite signs
to the observed score. This form uses the very same multiplicities
as the marker subset experiment. -/
theorem grouped_alignment (base : ℤ → ℕ) (α : ℤ → G) (w u : ℕ) (ℓ : ℤ)
    (ht : t ∈ bands K) :
    (ℓ + ((w:ℤ)+1)*t + u +
        (∑ a ∈ bands K, -change base w u t a) +
        (∑ m, visits α t m • (if 0 ≤ t then (-1:ℤ) else 1)),
      α t + ∑ m, visits α t m • (if 0 ≤ t then -m else m)) = (ℓ,α 0) := by
  have scalar (n : ℕ) : (if 0 ≤ t then (-1:ℤ) else 1) = -unitGain t n := by
    unfold unitGain
    split <;> rfl
  have inc (n : ℕ) : (if 0 ≤ t then -markerRow α t n else markerRow α t n) =
      -markerGain α t n := by
    unfold markerGain
    split
    · rfl
    rw [neg_neg]
  rw [grouped α t (fun _ => if 0 ≤ t then (-1:ℤ) else 1),
    grouped α t (fun m => if 0 ≤ t then -m else m)]
  have units : (∑ _ ∈ range t.natAbs, if 0 ≤ t then (-1:ℤ) else 1) =
      ∑ n ∈ range t.natAbs, -unitGain t n := sum_congr rfl fun n _ => scalar n
  rw [units]
  simp_rw [inc,sum_neg_distrib,← sub_eq_add_neg,sub_sub]
  exact inverse_alignment base α w u ℓ ht

#print axioms grouped
#print axioms visits_total
#print axioms visits_bound
#print axioms all_visits
#print axioms grouped_alignment
end
end Reversal.Walk
