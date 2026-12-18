import Sign
import Joint

/-!
For monotone binary outcomes the interval test is exact, even with
monotonicity required on the entire product. A failure is witnessed
by one fixed outcome with a negative coefficient at every optimum.
-/
namespace LocalFlags
open Finset
open scoped Classical
variable {P : Type} [PartialOrder P] [Fintype P] {r : ℕ}

def Reverses (ρ : P → ℝ) (j : Fin r) (G : (Fin r → P) → Bool) : Prop :=
  Monotone (yes G) ∧ (∃ c β, Optimal ρ (fun x => yes G x.val) c β) ∧
    ∀ c β, Optimal ρ (fun x => yes G x.val) c β → β j < 0

theorem Stable.safe {ρ : P → ℝ} (safe : Stable ρ r) (j : Fin r) (G : (Fin r → P) → Bool) :
    ¬ Reverses ρ j G := by
  rintro ⟨mono,⟨c,β,opt⟩,neg⟩
  refine (neg c β opt).not_ge (safe j G ?_ c β opt)
  intro a b same le
  apply mono
  intro k
  by_cases e : k = j
  · exact e.symm ▸ le
  · exact (same k e).le

variable [BoundedOrder P] [Nontrivial P]

theorem reversal (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (G : (Fin r → P) → Bool)
    (hm : Monotone (yes G)) (pos : 0 < ∑ x, yes G x.val * d x) :
    Reverses ρ j G := by
  obtain ⟨opt,eq⟩ := coefficients ρ step j d hd (fun x => yes G x.val)
  exact ⟨hm,opt,fun c β sol => by rw [eq c β sol]; exact neg_neg_of_pos pos⟩

theorem failure_iff (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) : ¬ Tests ρ r ↔ ∃ (j : Fin r) (G : (Fin r → P) → Bool), Reverses ρ j G := by
  constructor
  · intro fail
    obtain ⟨j,d,H,hd,hm,pos⟩ := binary ρ step hr fail
    obtain ⟨G,mon,good,_⟩ := joint ρ step j d hd H hm pos
    exact ⟨j,G,reversal ρ step j d hd G mon good⟩
  · rintro ⟨j,G,rev⟩ tests
    exact ((sign_iff ρ step hr).mp tests).safe j G rev

/-- The same probability law must work simultaneously for all real scores. -/
def Averages (ρ : P → ℝ) (j : Fin r) : Prop :=
  ∃ p : Step P j → ℝ, (∀ e, 0 ≤ p e) ∧ (∑ e, p e) = 1 ∧
    ∀ (h : W r P → ℝ) (c : ℝ) (β : Fin r → ℝ), Optimal ρ h c β →
      β j = ∑ e, p e * (h e.val.2 - h e.val.1)

theorem averages (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (j : Fin r) (d : W r P → ℝ) (hd : Dual ρ j d) (law : Law j d) :
    Averages ρ j := by
  obtain ⟨p,hp,total,eq⟩ := law
  refine ⟨p,hp,total,fun h c β opt => ?_⟩
  rw [(coefficients ρ step j d hd h).2 c β opt]
  let f (e : Step P j) := Flux.edge (fun t : Step P j => t.val.1)
    (fun t => t.val.2) e
  have ed : d = Flux.D f p := funext eq
  rw [ed,Flux.dot_D,← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp only [f,Flux.edge,mul_sub,sum_sub_distrib]
  simp

omit [BoundedOrder P] [Nontrivial P] in
theorem Averages.safe {ρ : P → ℝ} {j : Fin r} (av : Averages ρ j)
    (G : (Fin r → P) → Bool) : ¬ Reverses ρ j G := by
  rintro ⟨mono,⟨c,β,opt⟩,neg⟩
  obtain ⟨p,hp,_,eq⟩ := av
  have hn := neg c β opt
  rw [eq _ _ _ opt] at hn
  apply hn.not_ge
  apply sum_nonneg
  intro e _
  apply mul_nonneg (hp e)
  apply sub_nonneg.mpr
  apply mono
  intro k
  by_cases h : k = j
  · subst k
    exact e.property.2.le
  · exact (e.property.1 k h).le

theorem averages_iff (ρ : P → ℝ) (step : ∀ x y : P, x ⋖ y → ρ y - ρ x = 1)
    (hr : 2 ≤ r) : Tests ρ r ↔ ∀ j : Fin r, Averages ρ j := by
  constructor
  · intro tests j
    obtain ⟨d,hd,law⟩ := (criterion ρ step hr).mpr tests j
    exact averages ρ step j d hd law
  · intro ok
    by_contra fail
    obtain ⟨j,G,rev⟩ := (failure_iff ρ step hr).mp fail
    exact (ok j).safe G rev

#print axioms averages
#print axioms Averages.safe
#print axioms averages_iff
#print axioms Stable.safe
#print axioms reversal
#print axioms failure_iff
end LocalFlags
