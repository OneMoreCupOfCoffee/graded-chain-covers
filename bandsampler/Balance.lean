import Walk

/-!
Endpoint conservation. At a fixed label every continuing path is
counted once in the parent sum and once in the required-child sum.
The difference is the number of early terminations. Cancelling the
interior levels leaves the peak multiplicity minus one per seed.
-/
namespace BandSampler
open Finset
open scoped Classical
noncomputable section

private theorem change_count {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    (f : U → V ⊕ E) (full : ∀ c, load f (.inl c) = 1) (v : V → E) (e : E) :
    (∑ x, if Sum.elim v id (f x) = e then 1 else 0) =
      (∑ c, if v c = e then 1 else 0) + load f (.inr e) := by
  let t (y : V ⊕ E) := if Sum.elim v id y = e then (1:ℕ) else 0
  have reindex : (∑ x, t (f x)) = ∑ y, load f y * t y := by
    simp only [load,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (f x)]
    · simp
    · intro y _ h
      simp [Ne.symm h]
    simp
  rw [Fintype.sum_sum_type] at reindex
  rw [show (∑ x, if Sum.elim v id (f x) = e then 1 else 0) = ∑ x, t (f x) from rfl,
    reindex]
  apply congrArg₂ Nat.add
  · simp only [full,one_mul,t,Sum.elim_inl]
    exact sum_congr rfl fun _ _ => by congr 1
  rw [sum_eq_single e]
  · simp [t]
  · intro z _ ne
    simp [t,ne]
  simp

private theorem telescope (n : ℕ) (g : ℕ → ℕ) :
    (∑ i : Fin n, g (i.val+1)) + g 0 = (∑ i : Fin n, g i.val) + g n := by
  have l := Fin.sum_univ_succ (fun i : Fin (n+1) => g i.val)
  have r := Fin.sum_univ_castSucc (fun i : Fin (n+1) => g i.val)
  rw [add_comm]
  exact l.symm.trans r

theorem add_round {d n k : ℕ} (h : Rounded d n k) (hn : 0 < n) (s : ℕ) :
    Rounded (d + s * n) n (k + s) := by
  unfold Rounded at h ⊢
  rw [Nat.mul_comm s, Nat.add_mul_div_left _ _ hn,Nat.add_mul_mod_self_left]
  omega

variable {L : ℕ → Type} [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
variable {S : Type} [Fintype S] {n : ℕ}

omit [∀ i, Nonempty (L i)] in
theorem total_cost (L : ℕ → Type) [∀ i, Fintype (L i)] (S : Type) [Fintype S] (n : ℕ)
    (le : ∀ i < n, Fintype.card (L i) ≤ Fintype.card (L (i+1))) :
    cost S (fun i : Fin n => L (i.val+1)) (fun i => L i.val) +
       Fintype.card S * Fintype.card (L 0) = Fintype.card S * Fintype.card (L n) := by
  let m (i : ℕ) := Fintype.card (L i)
  rw [cost,← Nat.mul_add]
  apply congrArg (Fintype.card S * ·)
  have h := telescope n m
  have diff : (∑ i : Fin n, (m (i.val+1)-m i.val)) + (∑ i : Fin n, m i.val) =
      (∑ i : Fin n, m (i.val+1)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel (le i.val i.isLt)
  change (∑ i : Fin n, (m (i.val+1)-m i.val)) + m 0 = m n
  omega

def visits (g : Rules L S n) (e : L 0) (i : ℕ) : ℕ :=
  ∑ s, ∑ x : L i, if finish g s i x = e then 1 else 0

private theorem sum_side (n : ℕ) (X : Fin n → Type) [∀ i, Fintype (X i)]
    (f : Side S X → ℕ) :
    (∑ p, f p) = ∑ i, ∑ s, ∑ x : X i, f (s,⟨i,x⟩) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma]
  rw [sum_comm]

theorem conserve (g : Rules L S n) (full : ∀ c, load (flat g) (.inl c) = 1) (e : L 0) :
    visits g e n = load (flat g) (.inr e) + Fintype.card S := by
  let v (c : Children L S n) := finish g c.1 c.2.1.val c.2.2
  have h := change_count (flat g) full v e
  have step (p : Parents L S n) :
      Sum.elim v id (flat g p) = finish g p.1 (p.2.1.val+1) p.2.2 := by
    obtain ⟨s,i,x⟩ := p
    dsimp only [flat]
    rw [finish,dite_eq_left i.isLt]
    cases g i s x <;> rfl
  simp_rw [step] at h
  rw [sum_side n (fun i => L (i.val+1)),sum_side n (fun i => L i.val)] at h
  change (∑ i : Fin n, visits g e (i.val+1)) =
    (∑ i : Fin n, visits g e i.val) + load (flat g) (.inr e) at h
  have init : visits g e 0 = Fintype.card S := by
    have one (s : S) : (∑ x : L 0, if finish g s 0 x = e then 1 else 0) = 1 := by
      rw [sum_eq_single e]
      · simp [finish]
      · intro y _ ne
        simp [finish,ne]
      simp
    simp only [visits,one,sum_const,card_univ,smul_eq_mul,mul_one]
  have eq := telescope n (visits g e)
  omega

theorem endpoints (K : Steps L) (S : Type) [Fintype S] (n : ℕ)
    (le : ∀ i < n, Fintype.card (L i) ≤ Fintype.card (L (i+1))) :
    ∃ g : Rules L S n, Legal K g ∧
      (∀ c, load (flat g) (.inl c) = 1) ∧
      (∀ s x, 0 < (toEnd K n).k x (finish g s n x)) ∧
      ∀ e, Rounded (Fintype.card S * Fintype.card (L n))
        (Fintype.card (L 0)) (visits g e n) := by
  obtain ⟨g,ok,full,counts⟩ := rules K S n le
  refine ⟨g,ok,full,fun s x => follows K ok s n le_rfl x,fun e => ?_⟩
  rw [conserve g full e,← total_cost L S n le]
  exact add_round (counts e) Fintype.card_pos _

#print axioms total_cost
#print axioms conserve
#print axioms endpoints
end
end BandSampler
