import BandWalk

/-!
A marker row is named by a difference of prescribed hashes. Moving
backwards removes a high site and therefore subtracts the named row.
The starting rank and hash are recovered simultaneously.
-/
namespace Reversal.Walk
open Finset

variable {G : Type} [AddCommGroup G] {K : ℕ} {t : ℤ}

def place (t : ℤ) (n : ℕ) : ℤ := if 0 ≤ t then n else -(n:ℤ)

def markerRow (α : ℤ → G) (t : ℤ) (n : ℕ) : G :=
  if 0 ≤ t then α (place t (n+1)) - α (place t n)
  else α (place t n) - α (place t (n+1))

def markerGain (α : ℤ → G) (t : ℤ) (n : ℕ) : G :=
  if 0 ≤ t then markerRow α t n else -markerRow α t n

def unitGain (t : ℤ) (_n : ℕ) : ℤ := if 0 ≤ t then 1 else -1

theorem place_zero (t : ℤ) : place t 0 = 0 := by simp [place]

theorem place_end (t : ℤ) : place t t.natAbs = t := by
  unfold place
  split <;> omega

/-- All reads of the extended hash function are within the finite schedule. -/
theorem place_mem (ht : t ∈ bands K) {n : ℕ} (hn : n ≤ t.natAbs) :
    place t n ∈ bands K := by
  obtain ⟨l,h⟩ := mem_Ico.mp ht
  rw [bands,mem_Ico,place]
  split <;> omega

theorem marker_count (ht : t ∈ bands K) :
    t.natAbs ≤ K ∧ (traversed K t).card + (if 0 ≤ t then 0 else 1) = t.natAbs := by
  rw [traverse_card ht]
  obtain ⟨l,h⟩ := mem_Ico.mp ht
  split <;> omega

theorem gain_step (α : ℤ → G) (t : ℤ) (n : ℕ) :
    markerGain α t n = α (place t (n+1)) - α (place t n) := by
  unfold markerGain markerRow
  split
  · rfl
  exact neg_sub _ _

theorem marker_hash (α : ℤ → G) (t : ℤ) :
    (∑ n ∈ range t.natAbs, markerGain α t n) = α t - α 0 := by
  simp_rw [gain_step]
  rw [sum_range_sub (fun n => α (place t n)),place_end,place_zero]

theorem marker_rank (t : ℤ) :
    (∑ n ∈ range t.natAbs, unitGain t n) = t := by
  have step (n : ℕ) : unitGain t n = markerGain (fun z => z) t n := by
    rw [gain_step]
    unfold unitGain place
    split <;> omega
  simp_rw [step]
  rw [marker_hash,sub_zero]

theorem total_rank (base : ℤ → ℕ) (w u : ℕ) (ht : t ∈ bands K) :
    (∑ a ∈ bands K, change base w u t a) + (∑ n ∈ range t.natAbs, unitGain t n) =
      ((w:ℤ)+1)*t+u := by
  rw [ordinary_change base w u ht,marker_rank]
  ring

/-- Subtract the changes of the physical rows from the target score.
The initial hash is always the one prescribed at band zero. -/
theorem inverse_alignment (base : ℤ → ℕ) (α : ℤ → G) (w u : ℕ) (ℓ : ℤ)
    (ht : t ∈ bands K) :
    (ℓ + ((w:ℤ)+1)*t + u -
      ((∑ a ∈ bands K, change base w u t a) + ∑ n ∈ range t.natAbs, unitGain t n),
      α t - ∑ n ∈ range t.natAbs, markerGain α t n) = (ℓ,α 0) := by
  rw [total_rank base w u ht,marker_hash,sub_sub_cancel,add_assoc,add_sub_cancel_right]

#print axioms place_zero
#print axioms place_end
#print axioms place_mem
#print axioms marker_count
#print axioms gain_step
#print axioms marker_hash
#print axioms marker_rank
#print axioms total_rank
#print axioms inverse_alignment
end Reversal.Walk
