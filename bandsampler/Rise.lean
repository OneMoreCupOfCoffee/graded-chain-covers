import Balance

/-!
Each required child has a parent. Select one, then follow these
continuations in the reverse direction to obtain the unique owning peak.
-/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section
variable {L : ℕ → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
variable {S : Type} [Fintype S] {n : ℕ}

abbrev Up (L : ℕ → Type) (S : Type) (n : ℕ) :=
  ∀ (i : Fin n), S → L i.val → L (i.val+1)

omit [∀ i, Nonempty (L i)] in
theorem parent (g : Rules L S n) (full : ∀ c, load (flat g) (.inl c) = 1) :
    ∃ r : Up L S n, ∀ i s x, g i s (r i s x) = .inl x := by
  have localParent (i : Fin n) (s : S) (x : L i.val) :
      ∃ y, g i s y = .inl x := by
    have c := full (s,⟨i,x⟩)
    have somep : ∃ p, flat g p = .inl (s,⟨i,x⟩) := by
      by_contra! no
      simp [load,no] at c
    obtain ⟨⟨t,j,y⟩,h⟩ := somep
    dsimp only [flat] at h
    cases eq : g j t y with
    | inl z =>
      rw [eq] at h
      change Sum.inl (α:=Children L S n) (β:=L 0) (t,⟨j,z⟩) = .inl (s,⟨i,x⟩) at h
      cases Sum.inl.inj h
      exact ⟨_,eq⟩
    | inr e =>
      simp [encode,eq] at h
  choose r hr using localParent
  exact ⟨r,hr⟩

def rise (r : Up L S n) (s : S) (i : ℕ) (x : L i) : L n :=
  if h : i < n then rise r s (i+1) (r ⟨i,h⟩ s x)
  else if eq : i = n then eq ▸ x else Classical.choice (inferInstance : Nonempty (L n))
termination_by n-i

omit [∀ i, Fintype (L i)] [Fintype S] in
theorem rise_peak (r : Up L S n) (s : S) (x : L n) : rise r s n x = x := by
  rw [rise]
  simp

omit [∀ i, Fintype (L i)] [Fintype S] in
theorem rise_step (r : Up L S n) (s : S) {i : ℕ} (h : i < n) (x : L i) :
    rise r s i x = rise r s (i+1) (r ⟨i,h⟩ s x) := by rw [rise,dite_eq_left h]

variable (g : Rules L S n) (r : Up L S n)
    (inv : ∀ i s x, g i s (r i s x) = .inl x)

include inv
omit [∀ i, Fintype (L i)] [Fintype S] in
theorem rise_injective (s : S) (i : ℕ) (hi : i ≤ n) :
    Function.Injective (rise r s i) := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro x y h
    simpa only [rise_peak] using h
  | of_succ i h ih =>
    intro x y e
    rw [rise_step r s h,rise_step r s h (x:=y)] at e
    have eq := congrArg (g ⟨i,h⟩ s) (ih e)
    simpa only [inv,Sum.inl.injEq] using eq

omit [∀ i, Fintype (L i)] [Fintype S] in
theorem rise_finish (s : S) (i : ℕ) (hi : i ≤ n) (x : L i) :
    finish g s n (rise r s i x) = finish g s i x := by
  induction hi using Nat.decreasingInduction with
  | self => rw [rise_peak]
  | of_succ i h ih =>
    rw [rise_step r s h,ih]
    conv_lhs => rw [finish,dite_eq_left h,inv]
    rfl

#print axioms parent
#print axioms rise_injective
#print axioms rise_finish
end
end BandSampler
