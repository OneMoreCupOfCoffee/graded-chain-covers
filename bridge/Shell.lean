import Types
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Concentration at a largest weak layer. Translating a histogram by
moving a fixed number of letters from one symbol to another sends
the entire tail for that pair injectively into a single layer.
The maximality hypothesis bounds the tail without a limit theorem.
-/
namespace Shell
open Finset Types
open scoped Classical
noncomputable section
variable {X J : Type} [Fintype X] {R : X → J → ℕ} {n K t : ℕ}
variable {m : J → ℕ} {c : X → ℕ}

def size (c : X → ℕ) : ℕ := ∑ a, c a

def profile (R : X → J → ℕ) (c : X → ℕ) : J → ℕ := fun j => ∑ a, c a * R a j

def layer (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) : Finset (X → ℕ) :=
  (Fintype.piFinset (fun _ : X => range (n+1))).filter
    fun c => size c = n ∧ profile R c = m

theorem mem_layer : c ∈ layer R n m ↔ size c = n ∧ profile R c = m := by
  rw [layer, mem_filter, and_iff_right_of_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro a
  rw [mem_range, Nat.lt_succ_iff, ← h.1]
  exact single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ _)

def shell (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (K t : ℕ) : Finset (X → ℕ) :=
  (layer R n m).filter (fun c => ∀ a b, c a ≤ c b + 12*K^3*t)

theorem mem_shell :
    c ∈ shell R n m K t ↔ c ∈ layer R n m ∧ ∀ a b, c a ≤ c b + 12*K^3*t :=
  mem_filter

theorem profile_hist (R : X → J → ℕ) (w : Fin n → X) :
    profile R (hist w) = (fun j => ∑ i, R (w i) j) := by
  funext j
  simpa only [profile, smul_eq_mul] using (sum_word w (fun a => R a j)).symm

theorem hist_mem_layer (R : X → J → ℕ) (w : Fin n → X) (m : J → ℕ) :
    hist w ∈ layer R n m ↔ (fun j => ∑ i, R (w i) j) = m := by
  rw [mem_layer, size, sum_hist, profile_hist, and_iff_right rfl]

theorem card_layer (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) :
    (univ.filter (fun w : Fin n → X => (fun j => ∑ i, R (w i) j) = m)).card =
    ∑ c ∈ layer R n m, mass c := by
  simpa only [hist_mem_layer] using
    card_types (n := n) (layer R n m) (fun _ h => (mem_layer.mp h).1)

theorem sum_layer (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (f : (X → ℕ) → ℝ) :
    (∑ w : Fin n → X with (fun j => ∑ i, R (w i) j) = m, f (hist w)) =
    ∑ c ∈ layer R n m, (mass c : ℝ) * f c := by
  have h := sum_fiberwise_eq_sum_filter' (univ : Finset (Fin n → X)) (layer R n m) hist f
  simp only [hist_mem_layer] at h
  rw [← h]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_const, card_hist c (mem_layer.mp hc).1, nsmul_eq_mul]

#print axioms mem_layer
#print axioms mem_shell
#print axioms profile_hist
#print axioms hist_mem_layer
#print axioms card_layer
#print axioms sum_layer

/- Moving D letters from a to b preserves size. The change in profile
depends on a, b and D only, and the operation is injective on its domain. -/
private def move (a b : X) (D : ℕ) (c : X → ℕ) (x : X) : ℕ :=
  if x = a then c x - D else if x = b then c x + D else c x

omit [Fintype X] in
private theorem balance {a b : X} {D : ℕ} (ne : a ≠ b) (ha : D ≤ c a) (x : X) :
    move a b D c x + (if x = a then D else 0) = c x + (if x = b then D else 0) := by
  by_cases eq : x = a
  · subst x
    simp [move, ne, ha]
  · simp only [move, ite_eq_right eq]
    split <;> simp

private theorem move_size {a b : X} {D : ℕ} (ne : a ≠ b) (ha : D ≤ c a) :
    size (move a b D c) = size c := by
  have h := sum_congr (s₁ := univ) rfl fun x _ => balance ne ha x
  simpa [size, sum_add_distrib] using h

private theorem move_profile {a b : X} {D : ℕ} (ne : a ≠ b) (ha : D ≤ c a)
    (R : X → J → ℕ) :
    profile R (move a b D c) = fun j => profile R c j + D * R b j - D * R a j := by
  funext j
  have h : profile R (move a b D c) j + D * R a j = profile R c j + D * R b j := by
    have hw := sum_congr (s₁ := univ) rfl fun x _ =>
      congrArg (fun z => z * R x j) (balance ne ha x)
    simpa [profile, add_mul, sum_add_distrib, ite_mul] using hw
  omega

private theorem denominator {a b : X} {D : ℕ} (ne : a ≠ b) (ha : D ≤ c a) :
    (∏ x, (move a b D c x).factorial) * (c a - D + 1).ascFactorial D =
    (∏ x, (c x).factorial) * (c b + 1).ascFactorial D := by
  have h : ∀ x, (move a b D c x).factorial *
      (if x = a then (c a - D + 1).ascFactorial D else 1) =
      (c x).factorial * (if x = b then (c b + 1).ascFactorial D else 1) := by
    intro x
    by_cases e : x = a
    · subst x
      simp [move, ne, Nat.factorial_mul_ascFactorial, ha]
    by_cases f : x = b
    · subst x
      simp [move, ne.symm, Nat.factorial_mul_ascFactorial]
    simp [move, e, f]
  have all := prod_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [prod_mul_distrib] at all
  simpa using all

private theorem move_mass {a b : X} {D : ℕ} (ne : a ≠ b) (ha : D ≤ c a) :
    mass (move a b D c) * (c b + 1).ascFactorial D =
    mass c * (c a - D + 1).ascFactorial D := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < ∏ x, (c x).factorial from
    prod_pos fun _ _ => Nat.factorial_pos _)
  rw [mul_right_comm (mass c), mass_spec, mul_assoc, mul_comm ((c b + 1).ascFactorial D),
    ← denominator ne ha, ← mul_assoc, mass_spec]
  change (size (move a b D c)).factorial * _ = (size c).factorial * _
  rw [move_size ne ha]

/- Bernoulli's inequality in integer arithmetic, iterated four times. -/
private theorem factor_gain (x g d K : ℕ) (hx : 0 < x) (h : K*x ≤ d*g) :
    K * x^d ≤ (x+g)^d := by
  have step (l : ℕ) : l*g*x^l ≤ x*(x+g)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have bound := Nat.pow_le_pow_left (show x ≤ x+g by omega) l
      calc
        _ = l*g*x^l*x + x*g*x^l := by ring
        _ ≤ x*(x+g)^l*x + x*g*(x+g)^l :=
          Nat.add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ bound)
        _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← mul_assoc, mul_comm x K]
  exact le_trans (Nat.mul_le_mul_right _ h) (step d)

private theorem four_blocks (x y K t : ℕ) (hx : 0 < x)
    (bound : x ≤ 4*K^4*t^2) (gap : x+4*K^3*t ≤ y) :
    K^4 * x^(4*K^2*t) ≤ y^(4*K^2*t) := by
  have h : K*x ≤ (K^2*t)*(4*K^3*t) := by
    calc
      _ ≤ K*(4*K^4*t^2) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  have small := (factor_gain _ _ _ _ hx h).trans (Nat.pow_le_pow_left gap _)
  have large := Nat.pow_le_pow_left small 4
  rw [mul_pow, ← pow_mul, ← pow_mul, show K^2*t*4 = 4*K^2*t by ring] at large
  exact large

private theorem growth {a b : X} (hK : 0 < K) (ht : 0 < t)
    (hn : n ≤ 4*K^4*t^2) (hc : size c = n) (far : c b + 12*K^3*t < c a) :
    K^4 * mass c ≤ mass (move a b (4*K^2*t) c) := by
  let D := 4*K^2*t
  have hD : D ≤ 4*K^3*t := by
    dsimp [D]
    exact Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right hK (by decide)
  have hd : 0 < D := by unfold D; positivity
  have aux : 12*K^3*t = 3*(4*K^3*t) := by ring
  have ne : a ≠ b := by intro eq; subst b; omega
  have ha : D ≤ c a := by omega
  have top : c a ≤ n := hc ▸ (single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (mem_univ a))
  have h := four_blocks (c b + D) (c a - D + 1) K t (by omega) (by omega) (by omega)
  have factor : K^4 * (c b + 1).ascFactorial D ≤ (c a - D + 1).ascFactorial D :=
    (Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)).trans
      (h.trans (Nat.pow_succ_le_ascFactorial _ _))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (c b + 1).ascFactorial D by
    exact lt_of_lt_of_le (by positivity) (Nat.pow_succ_le_ascFactorial _ _))
  rw [move_mass ne ha, mul_comm (K^4), mul_assoc]
  exact Nat.mul_le_mul_left _ factor

private def tail (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (K t : ℕ) (a b : X) :=
  (layer R n m).filter fun c => c b + 12*K^3*t < c a

private theorem one_tail (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (K t : ℕ)
    (hK : 0 < K) (ht : 0 < t) (hn : n ≤ 4*K^4*t^2)
    (peak : ∀ m', (∑ c ∈ layer R n m', mass c) ≤ ∑ c ∈ layer R n m, mass c)
    (a b : X) :
    K^4 * (∑ c ∈ tail R n m K t a b, mass c) ≤ ∑ c ∈ layer R n m, mass c := by
  let D := 4*K^2*t
  let s := tail R n m K t a b
  let m' : J → ℕ := fun j => m j + D * R b j - D * R a j
  have heavy (c : X → ℕ) (hc : c ∈ s) : a ≠ b ∧ D ≤ c a := by
    have far : c b + 12*K^3*t < c a := (mem_filter.mp hc).2
    have dl : D ≤ 4*K^3*t :=
      Nat.mul_le_mul_right _ <| Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right hK (by decide)
    have aux : 12*K^3*t = 3*(4*K^3*t) := by ring
    exact ⟨fun e => by subst b; omega, by omega⟩
  have inj : Set.InjOn (move a b D) s := by
    intro c hc d hd eq
    obtain ⟨ne, sc⟩ := heavy c hc
    have sd := (heavy d hd).2
    funext x
    have t1 := balance ne sc x
    have t2 := balance ne sd x
    rw [eq] at t1
    exact Nat.add_right_cancel (t1.symm.trans t2)
  have sub : s.image (move a b D) ⊆ layer R n m' := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hd
    obtain ⟨ne, sc⟩ := heavy c hc
    obtain ⟨len, shape⟩ := mem_layer.mp (mem_filter.mp hc).1
    rw [mem_layer, move_size ne sc, move_profile ne sc, shape]
    exact ⟨len, rfl⟩
  calc
    _ ≤ ∑ d ∈ s.image (move a b D), mass d := by
      rw [sum_image inj, mul_sum]
      apply sum_le_sum
      intro c hc
      exact growth hK ht hn (mem_layer.mp (mem_filter.mp hc).1).1 (mem_filter.mp hc).2
    _ ≤ ∑ d ∈ layer R n m', mass d :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := peak m'

theorem shell_count (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (K t : ℕ)
    (hK : 0 < K) (ht : 0 < t) (hn : n ≤ 4*K^4*t^2)
    (peak : ∀ m', (∑ c ∈ layer R n m', mass c) ≤ ∑ c ∈ layer R n m, mass c) :
    K^4 * (∑ c ∈ layer R n m, mass c) ≤
      K^4 * (∑ c ∈ shell R n m K t, mass c) +
      (Fintype.card X)^2 * (∑ c ∈ layer R n m, mass c) := by
  let g (c : X → ℕ) (a b : X) := if c b + 12*K^3*t < c a then mass c else 0
  have cover : (∑ c ∈ layer R n m, mass c) ≤
      (∑ c ∈ shell R n m K t, mass c) + ∑ a, ∑ b, ∑ c ∈ tail R n m K t a b, mass c := by
    have eq : (∑ a, ∑ b, ∑ c ∈ tail R n m K t a b, mass c) =
        ∑ c ∈ layer R n m, ∑ a, ∑ b, g c a b := by
      rw [sum_comm (s := layer R n m)]
      apply sum_congr rfl
      intro a _
      rw [sum_comm (s := layer R n m)]
      simp only [tail, sum_filter, g]
    rw [eq, shell, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    split
    · exact Nat.le_add_right _ _
    · next bad =>
      push Not at bad
      obtain ⟨a, b, bad⟩ := bad
      rw [zero_add]
      have bound : g c a b ≤ ∑ a, ∑ b, g c a b :=
        (single_le_sum (f := g c a) (fun _ _ => Nat.zero_le _) (mem_univ b)).trans
          (single_le_sum (f := fun a => ∑ b, g c a b) (fun _ _ => Nat.zero_le _) (mem_univ a))
      simpa only [g, ite_eq_left bad] using bound
  apply le_trans (Nat.mul_le_mul_left (K^4) cover)
  rw [mul_add]
  apply Nat.add_le_add_left
  simp only [mul_sum]
  calc
    _ ≤ ∑ _a : X, ∑ _b : X, ∑ c ∈ layer R n m, mass c := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [← mul_sum]
      exact one_tail R n m K t hK ht hn peak a b
    _ = _ := by simp [pow_two, mul_assoc, mul_sum]

theorem shell_bound (R : X → J → ℕ) (n : ℕ) (m : J → ℕ) (K t : ℕ)
    (hK : 0 < K) (ht : 0 < t) (hn : n ≤ 4*K^4*t^2)
    (peak : ∀ m', (∑ c ∈ layer R n m', mass c) ≤ ∑ c ∈ layer R n m, mass c) :
    (1 - (Fintype.card X : ℝ)^2 / (K : ℝ)^4) * (∑ c ∈ layer R n m, (mass c : ℝ)) ≤
      ∑ c ∈ shell R n m K t, (mass c : ℝ) := by
  have bound : (K : ℝ)^4 * (∑ c ∈ layer R n m, (mass c : ℝ)) ≤
      (K : ℝ)^4 * (∑ c ∈ shell R n m K t, (mass c : ℝ)) +
      (Fintype.card X : ℝ)^2 * (∑ c ∈ layer R n m, (mass c : ℝ)) := by
    exact_mod_cast shell_count R n m K t hK ht hn peak
  rw [sub_mul, one_mul, sub_le_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [bound]

#print axioms shell_count
#print axioms shell_bound
end
end Shell
