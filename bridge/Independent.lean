import TaskEdges
import FiberFlow
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Minimal

/-!
For independent chains of prerequisites one can match every missing task
to a completed task in a larger state. Complete the missing task and all
its predecessors. Mark the least task added. Conversely delete the marked
task and all its successors, marking the greatest task deleted.
-/
namespace Tasks
open Finset
open scoped Classical
variable {A : Type} [PartialOrder A] {l u : DownSet A}

private abbrev Mark (l u : DownSet A) := Set.Icc l u × A

/-- The mark at the smaller state is the last task added, the mark at
the larger state the first. -/
private structure Paired (p q : Mark l u) : Prop where
  le : p.1 ≤ q.1
  last_in : p.2 ∈ q.1.val
  last_out : p.2 ∉ p.1.val
  first_in : q.2 ∈ q.1.val
  first_out : q.2 ∉ p.1.val
  ends : ∀ t : A, t ∈ q.1.val → t ∉ p.1.val → q.2 ≤ t ∧ t ≤ p.2

private theorem above_unique {p q s : Mark l u} (h : Paired p q) (k : Paired p s) :
    q = s := by
  have sub {a b : Mark l u} (x : Paired p a) (y : Paired p b) : a.1.val ≤ b.1.val := by
    intro t ht
    by_cases old : t ∈ p.1.val
    · exact y.le old
    · exact b.1.val.2 (x.ends t ht old).2 y.last_in
  have eq := le_antisymm (sub h k) (sub k h)
  apply Prod.ext (Subtype.ext eq)
  exact le_antisymm (h.ends _ (sub k h k.first_in) k.first_out).1
    (k.ends _ (sub h k h.first_in) h.first_out).1

private theorem below_unique {p q s : Mark l u} (h : Paired p s) (k : Paired q s) :
    p = q := by
  have sub {a b : Mark l u} (x : Paired a s) (y : Paired b s) : a.1.val ≤ b.1.val := by
    intro t ht
    by_contra missing
    exact x.first_out (a.1.val.2 (y.ends t (x.le ht) missing).1 ht)
  have eq := le_antisymm (sub h k) (sub k h)
  apply Prod.ext (Subtype.ext eq)
  exact le_antisymm (k.ends _ h.last_in (fun e => h.last_out (sub k h e))).2
    (h.ends _ k.last_in (fun e => k.last_out (sub h k e))).2

variable [Fintype A]

private noncomputable def missing (l u : DownSet A) : Finset (Mark l u) :=
  univ.filter fun p => p.2 ∈ u ∧ p.2 ∉ p.1.val

private noncomputable def present (l u : DownSet A) : Finset (Mark l u) :=
  univ.filter fun q => q.2 ∈ q.1.val ∧ q.2 ∉ l

private theorem add_block (hm : ∀ x a b : A, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (p : Mark l u) (hp : p ∈ missing l u) : ∃ q ∈ present l u, Paired p q := by
  obtain ⟨last, absent⟩ := (mem_filter.mp hp).2
  obtain ⟨a, ⟨ha, na⟩, least⟩ := exists_minimal_of_wellFoundedLT
    (fun t => t ≤ p.2 ∧ t ∉ p.1.val) ⟨p.2, le_rfl, absent⟩
  let y : Set.Icc l u := ⟨p.1.val ⊔ LowerSet.Iic p.2, p.1.property.1.trans le_sup_left,
    sup_le p.1.property.2 (LowerSet.Iic_le.mpr last)⟩
  have first : a ∈ y.val := (Or.inr ha : a ∈ p.1.val ∨ a ≤ p.2)
  refine ⟨(y, a), mem_filter.mpr ⟨mem_univ _, first, fun e => na (p.1.property.1 e)⟩,
    ⟨(show p.1.val ≤ p.1.val ⊔ LowerSet.Iic p.2 from le_sup_left),
      Or.inr le_rfl, absent, first, na, ?_⟩⟩
  intro t ht old
  have top := (show t ∈ p.1.val ∨ t ≤ p.2 from ht).resolve_left old
  exact ⟨(hm _ _ _ ha top).elim id (least ⟨top, old⟩), top⟩

private theorem remove_block (hs : ∀ x a b : A, x ≤ a → x ≤ b → a ≤ b ∨ b ≤ a)
    (q : Mark l u) (hq : q ∈ present l u) : ∃ p ∈ missing l u, Paired p q := by
  obtain ⟨first, outside⟩ := (mem_filter.mp hq).2
  obtain ⟨b, ⟨hb, inside⟩, greatest⟩ := exists_maximal_of_wellFoundedGT
    (fun t => q.2 ≤ t ∧ t ∈ q.1.val) ⟨q.2, le_rfl, first⟩
  let d : DownSet A := ⟨{t | t ∈ q.1.val ∧ ¬q.2 ≤ t}, by
    intro a c h ac
    exact ⟨q.1.val.2 h ac.1, fun e => ac.2 (e.trans h)⟩⟩
  have lo : l ≤ d := fun _ ht => ⟨q.1.property.1 ht, fun e => outside (l.2 e ht)⟩
  have hi : d ≤ q.1.val := fun _ ht => ht.1
  let x : Set.Icc l u := ⟨d, lo, hi.trans q.1.property.2⟩
  have absent : b ∉ x.val := fun e => e.2 hb
  refine ⟨(x, b), mem_filter.mpr ⟨mem_univ _, q.1.property.2 inside, absent⟩,
    ⟨hi, inside, absent, first, fun e => e.2 le_rfl, ?_⟩⟩
  intro t ht new
  have bottom : q.2 ≤ t := by
    by_contra bad
    exact new ⟨ht, bad⟩
  exact ⟨bottom, (hs _ _ _ bottom hb).elim id (greatest ⟨bottom, ht⟩)⟩

private theorem paired_sum (hm : ∀ x a b : A, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (hs : ∀ x a b : A, x ≤ a → x ≤ b → a ≤ b ∨ b ≤ a)
    (f : Set.Icc l u → ℝ) (hf : Monotone f) :
    ∑ p ∈ missing l u, f p.1 ≤ ∑ q ∈ present l u, f q.1 := by
  let g (p : Mark l u) := if h : p ∈ missing l u then (add_block hm p h).choose else p
  have hg (p : Mark l u) (h : p ∈ missing l u) : g p ∈ present l u ∧ Paired p (g p) := by
    simp only [g, dite_eq_left h]
    exact (add_block hm p h).choose_spec
  calc
    _ ≤ ∑ p ∈ missing l u, f (g p).1 := sum_le_sum fun p h => hf (hg p h).2.le
    _ = _ := by
      apply sum_bij (fun p _ => g p) (fun p h => (hg p h).1)
      · intro p hp q hq eq
        exact below_unique (eq ▸ (hg p hp).2) (hg q hq).2
      · intro q hq
        obtain ⟨p, hp, pair⟩ := remove_block hs q hq
        exact ⟨p, hp, above_unique (hg p hp).2 pair⟩
      · intro p _
        rfl

private theorem gap (x y : DownSet A) (h : x ≤ y) :
    rank y - rank x = ∑ a : A, if a ∈ y ∧ a ∉ x then (1 : ℝ) else 0 := by
  have expand (s : DownSet A) : rank s = ∑ a : A, if a ∈ s then (1 : ℝ) else 0 := by
    simp [rank]
  rw [expand, expand, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hx : t ∈ x
  · simp [hx, show t ∈ y from h hx]
  · simp [hx]

theorem pass (hm : ∀ x a b : A, a ≤ x → b ≤ x → a ≤ b ∨ b ≤ a)
    (hs : ∀ x a b : A, x ≤ a → x ≤ b → a ≤ b ∨ b ≤ a)
    (l u : DownSet A) (_h : l ≤ u) : LocalFlags.Pass rank l u := by
  apply (LocalFlags.pass_test rank step l u).mpr
  intro f test
  let : LocallyFiniteOrder (Set.Icc l u) :=
    LocallyFiniteOrder.ofFiniteIcc (fun _ _ => Set.toFinite _)
  have hf : Monotone f := by
    apply (monotone_iff_forall_covBy f).mpr
    intro x y cov
    apply test ⟨(x,y), ?_⟩
    refine ⟨cov.lt, ?_⟩
    intro z xz zy
    let m : Set.Icc l u := ⟨z, x.property.1.trans xz.le, zy.le.trans y.property.2⟩
    exact cov.2 (c := m) xz zy
  have a : (∑ x : Set.Icc l u, f x * (rank u - rank x.val)) =
      ∑ p ∈ missing l u, f p.1 := by
    rw [missing, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [gap _ _ x.property.2, mul_sum]
    simp
  have b : (∑ x : Set.Icc l u, f x * (rank x.val - rank l)) =
      ∑ q ∈ present l u, f q.1 := by
    rw [present, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [gap _ _ x.property.1, mul_sum]
    simp
  have e (x : Set.Icc l u) : f x * (rank l + rank u - 2 * rank x.val) =
      f x * (rank u - rank x.val) - f x * (rank x.val - rank l) := by ring
  simp only [e, sum_sub_distrib, a, b]
  exact sub_nonpos.mpr (paired_sum hm hs f hf)

#print axioms pass
end Tasks
