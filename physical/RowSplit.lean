import HashOnly

/-! Partition the physical sites by whole ordinary rows. All marker
sites and any unallocated sites lie on the second side. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K b m w : ℕ} {A : Deck rank r}
  (B : Space A X β S H K) (I : Finset β)

def rowSites : Finset X := I.biUnion B.row

abbrev RowLeft := {x : X // x ∈ B.rowSites I}
abbrev RowRight := {x : X // x ∉ B.rowSites I}

def rowSplit : X ≃ B.RowLeft I ⊕ B.RowRight I :=
  (Equiv.sumCompl (fun x => x ∈ B.rowSites I)).symm

theorem rowSplit_left (x : B.RowLeft I) : (B.rowSplit I).symm (.inl x) = x.val := rfl
theorem rowSplit_right (x : B.RowRight I) : (B.rowSplit I).symm (.inr x) = x.val := rfl

theorem mem_rowSites {x : X} : x ∈ B.rowSites I ↔ ∃ i ∈ I, x ∈ B.row i := mem_biUnion

theorem row_position {i : β} {x : X} (hx : x ∈ B.row i) :
    x ∈ B.rowSites I ↔ i ∈ I := by
  constructor
  · intro hs
    obtain ⟨j,hj,hx'⟩ := (B.mem_rowSites I).mp hs
    have eq : i = j := by
      by_contra ne
      exact disjoint_left.mp (B.apart i j ne) hx hx'
    exact eq.symm ▸ hj
  exact fun hi => (B.mem_rowSites I).mpr ⟨i,hi,hx⟩

theorem marker_right {j : Fin r × H} {x : X} (hx : x ∈ B.mark j) :
    x ∉ B.rowSites I := by
  intro hs
  obtain ⟨i,_,hi⟩ := (B.mem_rowSites I).mp hs
  exact disjoint_left.mp (B.free i j) hi hx

variable [Fintype X] [Fintype β]

def residualSites : Finset X := univ \ B.rowSites univ

theorem mem_residualSites {x : X} : x ∈ B.residualSites ↔ ∀ i, x ∉ B.row i := by
  simp [residualSites,mem_rowSites]

theorem residual_right {x : X} (hx : x ∈ B.residualSites) : x ∉ B.rowSites I := by
  intro hs
  obtain ⟨i,_,hi⟩ := (B.mem_rowSites I).mp hs
  exact B.mem_residualSites.mp hx i hi

theorem marker_residual {j : Fin r × H} {x : X} (hx : x ∈ B.mark j) :
    x ∈ B.residualSites := mem_sdiff.mpr ⟨mem_univ _,B.marker_right univ hx⟩

theorem right_parts {x : X} : x ∉ B.rowSites I ↔ x ∈ B.rowSites Iᶜ ∨ x ∈ B.residualSites := by
  constructor
  · intro h
    by_cases hx : x ∈ B.rowSites univ
    · obtain ⟨i,_,hi⟩ := (B.mem_rowSites univ).mp hx
      exact Or.inl ((B.row_position _ hi).mpr (mem_compl.mpr (mt (B.row_position I hi).mpr h)))
    exact Or.inr (mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  · rintro (h|h)
    · obtain ⟨i,hi,mem⟩ := (B.mem_rowSites Iᶜ).mp h
      exact mt (B.row_position I mem).mp (mem_compl.mp hi)
    exact B.residual_right I h

variable [Fintype S] [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B} {ℓ : Fin r → ℤ}

omit [Fintype X] [Fintype β] in
theorem Prepared.row_sites_card (h : B.Prepared b m w ℓ) (I : Finset β) :
    (B.rowSites I).card = I.card * b := by
  rw [rowSites,card_biUnion]
  · simp only [h.rows,sum_const,smul_eq_mul]
  exact fun i _ j _ ne => B.apart i j ne

theorem Prepared.residual_card (h : B.Prepared b m w ℓ) :
    B.residualSites.card = Fintype.card X - Fintype.card β * b := by
  rw [residualSites,card_sdiff_of_subset (subset_univ _),h.row_sites_card,card_univ,card_univ]

omit [Fintype β] in
theorem Prepared.left_size (h : B.Prepared b m w ℓ) (I : Finset β) :
    Fintype.card (B.RowLeft I) = I.card * b := by
  rw [Fintype.card_subtype]
  have eq : univ.filter (fun x => x ∈ B.rowSites I) = B.rowSites I := by ext; simp
  rw [eq,h.row_sites_card]

omit [Fintype β] in
theorem Prepared.right_size (h : B.Prepared b m w ℓ) (I : Finset β) :
    Fintype.card (B.RowRight I) = Fintype.card X - I.card * b := by
  have s := Fintype.card_congr (B.rowSplit I)
  rw [Fintype.card_sum,h.left_size] at s
  omega

theorem Prepared.row_sizes (h : B.Prepared b m w ℓ) (I : Finset β)
    (half : I.card = Fintype.card β / 2) (many : 12 ≤ Fintype.card β)
    (cover : 5 * Fintype.card X ≤ 6 * Fintype.card β * b) :
    Fintype.card X ≤ 3 * Fintype.card (B.RowLeft I) ∧
    Fintype.card X ≤ 3 * Fintype.card (B.RowRight I) := by
  have fits := card_le_univ (B.rowSites univ)
  rw [h.row_sites_card,card_univ] at fits
  have big := Nat.mul_le_mul_right b (show 2*Fintype.card β ≤ 5*I.card by omega)
  have small := Nat.mul_le_mul_right b (show 2*I.card ≤ Fintype.card β by omega)
  rw [h.left_size,h.right_size]
  rw [Nat.mul_assoc,Nat.mul_assoc] at big
  rw [Nat.mul_assoc] at small cover
  omega

#print axioms rowSplit_left
#print axioms rowSplit_right
#print axioms mem_rowSites
#print axioms row_position
#print axioms marker_right
#print axioms mem_residualSites
#print axioms residual_right
#print axioms marker_residual
#print axioms right_parts
#print axioms Prepared.row_sites_card
#print axioms Prepared.residual_card
#print axioms Prepared.left_size
#print axioms Prepared.right_size
#print axioms Prepared.row_sizes
end
end Tickets.Deck.Space
