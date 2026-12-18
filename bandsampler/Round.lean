import Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Round a matching with mandatory children and endpoint demands D / |E|.
Add one dummy per endpoint. It can fill its own last slot or go to a
shared sink of demand D % |E|. This includes zero remainder and zero D.
-/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section

variable {P V E : Type} [Fintype P] [Fintype V] [Fintype E] [Nonempty E]

def load {X Y : Type} [Fintype X] (f : X → Y) (y : Y) : ℕ :=
  ∑ x, if f x = y then 1 else 0

def Rounded (d n k : ℕ) : Prop :=
  d / n ≤ k ∧ k ≤ d / n + (if d % n = 0 then 0 else 1)

private def aug (D : ℕ) (w : P → V ⊕ E → ℝ) :
    P ⊕ E → (V ⊕ E) ⊕ Unit → ℝ :=
  Sum.elim (fun p => Sum.elim (w p) (fun _ => 0))
    (fun e => Sum.elim
      (Sum.elim (fun _ => 0) (fun j => if e = j then
       1 - ((D % Fintype.card E : ℕ) : ℝ) / Fintype.card E else 0))
      (fun _ => ((D % Fintype.card E : ℕ) : ℝ) / Fintype.card E))

private def cap (D : ℕ) : (V ⊕ E) ⊕ Unit → ℕ :=
  Sum.elim (Sum.elim (fun _ => 1) (fun _ => D / Fintype.card E + 1))
    (fun _ => D % Fintype.card E)

theorem round (D : ℕ) (w : P → V ⊕ E → ℝ)
    (nn : ∀ p y, 0 ≤ w p y) (row : ∀ p, ∑ y, w p y = 1)
    (must : ∀ v, ∑ p, w p (.inl v) = 1)
    (ends : ∀ e, ∑ p, w p (.inr e) = (D:ℝ) / Fintype.card E) :
    ∃ f : P → V ⊕ E, (∀ p, 0 < w p (f p)) ∧
      (∀ v, load f (.inl v) = 1) ∧
      ∀ e, Rounded D (Fintype.card E) (load f (.inr e)) := by
  let n := Fintype.card E
  have hn : 0 < n := Fintype.card_pos
  have np : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have small : ((D % n:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.mod_lt D hn).le
  have good : ∀ x y, 0 ≤ aug D w x y := by
    rintro (p|e) ((v|j)|u)
    · exact nn _ _
    · exact nn _ _
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ if e = j then 1 - ((D % n:ℕ):ℝ)/n else 0
      split
      · exact sub_nonneg.mpr ((div_le_one np).mpr small)
      exact le_rfl
    · exact div_nonneg (Nat.cast_nonneg _) np.le
  have unit : ∀ x, ∑ y, aug D w x y = 1 := by
    rintro (p|e)
    · rw [Fintype.sum_sum_type]
      simpa [aug] using row p
    simp [aug,Fintype.sum_sum_type]
  have full : ∀ y, ∑ x, aug D w x y = (cap D y : ℝ) := by
    rintro ((v|j)|u)
    · simp [aug,cap,Fintype.sum_sum_type,must]
    · rw [Fintype.sum_sum_type]
      simp only [aug,cap,Sum.elim_inl,Sum.elim_inr,ends,Finset.sum_ite_eq',
        mem_univ,ite_true,Nat.cast_add,Nat.cast_one]
      have h : (D:ℝ) = n * ((D/n:ℕ):ℝ) + ((D%n:ℕ):ℝ) := by
        exact_mod_cast (Nat.div_add_mod D n).symm
      change (D:ℝ)/n + (1 - ((D%n:ℕ):ℝ)/n) = ((D/n:ℕ):ℝ)+1
      field_simp
      linarith only [h]
    · rw [Fintype.sum_sum_type]
      simp [aug,cap,mul_div_cancel₀ _ np.ne',n]
  obtain ⟨g,live,eq⟩ := Flow.unit_transport (cap D) (aug D w) good unit full
  have real (p : P) : ∃ y, g (.inl p) = .inl y := by
    have h := live (.inl p)
    cases hg : g (.inl p) with
    | inl y => exact ⟨y,rfl⟩
    | inr u => simp [hg,aug] at h
  choose f hf using real
  have fixed (y : V ⊕ E) :
      load f y + (∑ e, if g (.inr e) = .inl y then 1 else 0) = cap D (.inl y) := by
    have h := eq (.inl y)
    rw [Fintype.sum_sum_type] at h
    rw [← h]
    apply congrArg₂ Nat.add
    · simp only [load,hf,Sum.inl.injEq]
      exact sum_congr rfl fun _ _ => by congr 1
    exact sum_congr rfl fun _ _ => by congr 1
  refine ⟨f,?_,?_,?_⟩
  · intro p
    have h := live (.inl p)
    rw [hf] at h
    exact h
  · intro v
    have off (e : E) : g (.inr e) ≠ .inl (.inl v) := by
      intro hg
      have h := live (.inr e)
      simp [hg,aug] at h
    simpa [off,cap] using fixed (.inl v)
  intro e
  have only (j : E) (_ : j ∈ univ) (ne : j ≠ e) :
      (if g (.inr j) = .inl (.inr e) then 1 else 0 : ℕ) = 0 := by
    refine ite_eq_right (fun hg => ?_)
    have h := live (.inr j)
    simp [hg,aug,ne] at h
  have h := fixed (.inr e)
  rw [sum_eq_single e only (by simp)] at h
  change load f (.inr e) + _ = D/n + 1 at h
  change D/n ≤ load f (.inr e) ∧ load f (.inr e) ≤ D/n + (if D%n = 0 then 0 else 1)
  by_cases z : D%n = 0
  · have hit : g (.inr e) = .inl (.inr e) := by
      have h' := live (.inr e)
      rcases hg : g (.inr e) with (v|j)|u
      · simp [hg,aug] at h'
      · by_cases hj : e = j
        · rw [hj]
        simp [hg,aug,hj] at h'
      · rw [hg] at h'
        change 0 < ((D%n:ℕ):ℝ)/n at h'
        simp [z] at h'
    rw [ite_eq_left hit] at h
    rw [ite_eq_left z]
    omega
  rw [ite_eq_right z]
  split at h <;> omega

#print axioms round
end
end BandSampler
