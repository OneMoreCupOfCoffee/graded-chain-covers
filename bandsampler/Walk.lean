import Seeded
import Mathlib.Algebra.BigOperators.Fin

/-!
Index levels outwards from the boundary, so a continuation goes from
level i+1 to i. Each local rule either continues one step or stops.
Every positive entry in the composed kernel witnesses an enclosing
endpoint, without any extra kernel hypothesis.
-/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section
variable {L : ℕ → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
variable {S : Type} [Fintype S] {n : ℕ}

abbrev Steps (L : ℕ → Type) [∀ i, Fintype (L i)] :=
  ∀ i : ℕ, Kernel (L (i+1)) (L i)

def toEnd (K : Steps L) : ∀ i : ℕ, Kernel (L i) (L 0)
  | 0 => Kernel.id (L 0)
  | i+1 => (K i).comp (toEnd K i)

theorem extend_pos (K : Steps L) {i : ℕ} {x : L (i+1)} {y : L i} {e : L 0}
    (first : 0 < (K i).k x y) (rest : 0 < (toEnd K i).k y e) :
    0 < (toEnd K (i+1)).k x e := by
  rw [toEnd]
  exact (mul_pos first rest).trans_le
    (single_le_sum (f:=fun z => (K i).k x z * (toEnd K i).k z e)
      (fun z _ => mul_nonneg ((K i).nn _ _) ((toEnd K i).nn _ _)) (mem_univ y))

abbrev Parents (L : ℕ → Type) (S : Type) (n : ℕ) := Side S (fun i : Fin n => L (i.val+1))
abbrev Children (L : ℕ → Type) (S : Type) (n : ℕ) := Side S (fun i : Fin n => L i.val)
abbrev Rules (L : ℕ → Type) (S : Type) (n : ℕ) :=
  ∀ i : Fin n, S → L (i.val+1) → L i.val ⊕ L 0

def Legal (K : Steps L) (g : Rules L S n) : Prop :=
  ∀ (i : Fin n) (s : S) (x : L (i.val+1)),
    Sum.elim (fun y => 0 < (K i.val).k x y)
      (fun z => 0 < (toEnd K (i.val+1)).k x z) (g i s x)

def encode (i : Fin n) (s : S) : L i.val ⊕ L 0 → Children L S n ⊕ L 0 :=
  Sum.elim (fun y => .inl (s,⟨i,y⟩)) Sum.inr

def flat (g : Rules L S n) (p : Parents L S n) : Children L S n ⊕ L 0 :=
  encode p.2.1 p.1 (g p.2.1 p.1 p.2.2)

theorem rules (K : Steps L) (S : Type) [Fintype S] (n : ℕ)
    (le : ∀ i < n, Fintype.card (L i) ≤ Fintype.card (L (i+1))) :
    ∃ g : Rules L S n, Legal K g ∧
      (∀ c : Children L S n, load (flat g) (.inl c) = 1) ∧
      ∀ e, Rounded (cost S (fun i : Fin n => L (i.val+1)) (fun i => L i.val))
        (Fintype.card (L 0)) (load (flat g) (.inr e)) := by
  obtain ⟨f,h,c,d⟩ := seeded (X:=fun i : Fin n => L (i.val+1)) (Y:=fun i => L i.val)
    (fun i => K i.val) (fun i => toEnd K (i.val+1)) S (fun i => le _ i.isLt)
  have next (i : Fin n) (s : S) (x : L (i.val+1)) :
      ∃ v : L i.val ⊕ L 0, encode i s v = f (s,⟨i,x⟩) ∧
        Sum.elim (fun y => 0 < (K i.val).k x y) (fun z => 0 < (toEnd K (i.val+1)).k x z) v := by
    have hh := h (s,⟨i,x⟩)
    cases he : f (s,⟨i,x⟩) with
    | inl t =>
      rw [he] at hh
      obtain ⟨y,eq,pos⟩ := hh
      exact ⟨.inl y,congrArg Sum.inl eq.symm,pos⟩
    | inr z =>
      rw [he] at hh
      exact ⟨.inr z,rfl,hh⟩
  choose g hg using next
  have eq : flat g = f := by
    funext p
    rcases p with ⟨s,i,x⟩
    exact (hg i s x).1
  refine ⟨g,fun i s x => (hg i s x).2,?_⟩
  rw [eq]
  exact ⟨c,d⟩

/-- Follow a rule to its enclosing endpoint. Only the prefix up to n
is used. Higher levels are assigned an arbitrary placeholder. -/
def finish (g : Rules L S n) (s : S) : ∀ i, L i → L 0
  | 0, x => x
  | i+1, x =>
    if h : i < n then Sum.elim (finish g s i) id (g ⟨i,h⟩ s x)
    else Classical.choice (inferInstance : Nonempty (L 0))

omit [Fintype S] in
theorem follows (K : Steps L) {g : Rules L S n} (ok : Legal K g) (s : S)
    (i : ℕ) (hi : i ≤ n) (x : L i) : 0 < (toEnd K i).k x (finish g s i x) := by
  induction i with
  | zero => simp [toEnd,Kernel.id,finish]
  | succ i ih =>
    have h : i < n := hi
    have step := ok ⟨i,h⟩ s x
    rw [finish,dite_eq_left h]
    cases eq : g ⟨i,h⟩ s x with
    | inl y =>
      rw [eq] at step
      exact extend_pos K (y:=y) step (ih h.le y)
    | inr z =>
      rw [eq] at step
      exact step

#print axioms extend_pos
#print axioms rules
#print axioms follows
end
end BandSampler
