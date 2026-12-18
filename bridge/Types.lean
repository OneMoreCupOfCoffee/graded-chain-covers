import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-!
The histogram of a word and the number of words with given counts.
Distinguish the c(a) copies of each letter a by labelling them with
Fin (c a). A bijection from positions to labelled copies determines a
word. Over each word of the correct type there are exactly ∏ c(a)!
ways of assigning the labels.
-/
namespace Types
open Finset
open scoped Classical
variable {X : Type} {n : ℕ}

noncomputable def hist (w : Fin n → X) (a : X) : ℕ :=
  (univ.filter fun i => w i = a).card

variable [Fintype X]

noncomputable def mass (c : X → ℕ) : ℕ := Nat.multinomial univ c

theorem mass_spec (c : X → ℕ) :
    mass c * ∏ a, (c a).factorial = (∑ a, c a).factorial := by
  rw [mul_comm]
  exact Nat.multinomial_spec univ c

theorem mass_pos (c : X → ℕ) : 0 < mass c := Nat.multinomial_pos univ c

theorem sum_hist (w : Fin n → X) : (∑ a, hist w a) = n := by
  simpa [hist] using sum_card_fiberwise_eq_card_filter univ univ w

theorem sum_word (w : Fin n → X) {Y : Type} [AddCommMonoid Y] (f : X → Y) :
    (∑ i, f (w i)) = ∑ a, hist w a • f a := by
  simpa [hist] using (sum_fiberwise_eq_sum_filter' univ univ w f).symm

/- Bijections respecting the given letters amount to independent
bijections between the fibers over each letter. -/
omit [Fintype X] in
private def byLetter {A B : Type} (f : A → X) (g : B → X) :
    {e : A ≃ B // g ∘ e = f} ≃ (∀ a, {i // f i = a} ≃ {t // g t = a}) where
  toFun e a := Equiv.subtypeEquiv e.val fun i => by
    have he : g (e.val i) = f i := congrFun e.property i
    exact ⟨fun h => he.trans h, fun h => he.symm.trans h⟩
  invFun h := ⟨Equiv.ofFiberEquiv h, funext (Equiv.ofFiberEquiv_map h)⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    rfl
  right_inv h := by
    funext a
    apply Equiv.ext
    rintro ⟨i, rfl⟩
    rfl

private abbrev Slots (c : X → ℕ) := Σ a, Fin (c a)

omit [Fintype X] in
private def slot (c : X → ℕ) (a : X) :
    {t : Slots c // t.1 = a} ≃ Fin (c a) where
  toFun t := ⟨t.val.2.val, t.val.2.isLt.trans_eq (congrArg c t.property)⟩
  invFun i := ⟨⟨a,i⟩,rfl⟩
  left_inv := by rintro ⟨⟨b,i⟩, h⟩; change b = a at h; subst b; rfl
  right_inv _ := rfl

private theorem fiber_card (c : X → ℕ) (w : Fin n → X) :
    Fintype.card {e : Fin n ≃ Slots c // Sigma.fst ∘ e = w} =
      if hist w = c then ∏ a, (c a).factorial else 0 := by
  rw [Fintype.card_congr (byLetter w (Sigma.fst : Slots c → X))]
  have hc (a : X) : Fintype.card {t : Slots c // t.1 = a} = c a :=
    (Fintype.card_congr (slot c a)).trans (Fintype.card_fin _)
  have hw (a : X) : Fintype.card {i // w i = a} = hist w a :=
    Fintype.card_subtype _
  split
  · next eq =>
    rw [Fintype.card_pi]
    refine prod_congr rfl fun a _ => ?_
    have same : Fintype.card {i // w i = a} = Fintype.card {t : Slots c // t.1 = a} := by
      rw [hc, hw, eq]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq same), hw, eq]
  · next ne =>
    apply Fintype.card_eq_zero_iff.mpr
    refine ⟨fun h => ne (funext fun a => ?_)⟩
    exact (hw a).symm.trans ((Fintype.card_congr (h a)).trans (hc a))

theorem card_hist (c : X → ℕ) (h : (∑ a, c a) = n) :
    (univ.filter (fun w : Fin n → X => hist w = c)).card = mass c := by
  let read (e : Fin n ≃ Slots c) : Fin n → X := Sigma.fst ∘ e
  have hc : Fintype.card (Fin n) = Fintype.card (Slots c) := by
    simp [Slots, h]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ a, (c a).factorial from
    prod_pos fun _ _ => Nat.factorial_pos _)
  rw [mass_spec, h]
  calc
    _ = ∑ w : Fin n → X, Fintype.card {e // read e = w} := by
      simp only [read, fiber_card, ← sum_filter, sum_const, smul_eq_mul]
    _ = Fintype.card (Fin n ≃ Slots c) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv read)
    _ = _ := by rw [Fintype.card_equiv (Fintype.equivOfCardEq hc), Fintype.card_fin]

theorem card_types (s : Finset (X → ℕ)) (h : ∀ c ∈ s, (∑ a, c a) = n) :
    (univ.filter (fun w : Fin n → X => hist w ∈ s)).card = ∑ c ∈ s, mass c := by
  rw [← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun c hc => card_hist c (h c hc)

#print axioms mass_spec
#print axioms mass_pos
#print axioms sum_hist
#print axioms sum_word
#print axioms card_hist
#print axioms card_types
end Types
