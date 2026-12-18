import FlagWords
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold

/-!
An adaptive two-observation lower bound for finite partially ordered sets.

Fix the rank t of the second observation. The rank of the first observation
may depend on the actual second state y. The pairs are indexed by (y,x)
so the sum over y comes directly from counting a disjoint union.
-/

namespace Adaptive
open FlagWords
open scoped Classical
noncomputable section
universe u
variable {X : Type u} [PartialOrder X]

/-- Convert the common-chain condition in the flag definition to pairs. -/
theorem strict_cover_iff {F : Finset (Finset X)} :
    StrictCover 2 F ↔ (∀ C ∈ F, Chain C) ∧
      ∀ x y : X, x < y → ∃ C ∈ F, x ∈ C ∧ y ∈ C := by
  constructor
  · rintro ⟨hc, cover⟩
    refine ⟨hc, ?_⟩
    intro x y h
    let f : Fin 2 → X := fun i => if i = 0 then x else y
    have hm : StrictMono f := by
      intro i j lt
      have i0 : i = 0 := by omega
      have j1 : j = 1 := by omega
      simpa [f, i0, j1] using h
    obtain ⟨C,hC,hf⟩ := cover ⟨f,hm⟩
    exact ⟨C,hC,by simpa [f] using hf 0,by simpa [f] using hf 1⟩
  · rintro ⟨hc, cover⟩
    refine ⟨hc, ?_⟩
    intro f
    obtain ⟨C,hC,hx,hy⟩ := cover _ _ (f.property (show (0 : Fin 2) < 1 by decide))
    refine ⟨C,hC,?_⟩
    intro i
    rcases (show i = 0 ∨ i = 1 by omega) with hi | hi
    · exact hi.symm ▸ hx
    · exact hi.symm ▸ hy

/-- Equality of ranks forces equality only for comparable states. -/
theorem chain_rank_unique {rank : X → ℕ} (hr : StrictMono rank)
    {C : Finset X} (hc : Chain C) {x y : X} (hx : x ∈ C) (hy : y ∈ C)
    (he : rank x = rank y) : x = y := by
  by_contra ne
  rcases hc x hx y hy with le | le
  · exact (hr (lt_of_le_of_ne le ne)).ne he
  · exact (hr (lt_of_le_of_ne le (Ne.symm ne))).ne he.symm

variable [Fintype X]

def seconds (rank : X → ℕ) (t : ℕ) : Finset X :=
  Finset.univ.filter (fun y => rank y = t)

def firsts (rank : X → ℕ) (y : X) (s : ℕ) : Finset X :=
  Finset.univ.filter (fun x => x < y ∧ rank x = s)

def selected (rank : X → ℕ) (t : ℕ) (k : X → ℕ) : Finset (Σ _ : X, X) :=
  (seconds rank t).sigma (fun y => firsts rank y (k y))

theorem mem_selected {rank : X → ℕ} {t : ℕ} {k : X → ℕ} {p : Σ _ : X, X} :
    p ∈ selected rank t k ↔ rank p.1 = t ∧ p.2 < p.1 ∧ rank p.2 = k p.1 := by
  simp [selected, seconds, firsts, Finset.mem_sigma]

theorem selected_card (rank : X → ℕ) (t : ℕ) (k : X → ℕ) :
    (selected rank t k).card =
      ∑ y ∈ seconds rank t, (firsts rank y (k y)).card :=
  Finset.card_sigma _ _

/-- A chain first determines y from t, then x from k(y). -/
theorem selected_unique {rank : X → ℕ} (hr : StrictMono rank) {t : ℕ}
    {k : X → ℕ} {C : Finset X} (hc : Chain C)
    {p q : Σ _ : X, X} (hp : p ∈ selected rank t k) (hq : q ∈ selected rank t k)
    (hpC : p.2 ∈ C ∧ p.1 ∈ C) (hqC : q.2 ∈ C ∧ q.1 ∈ C) : p = q := by
  obtain ⟨y,x⟩ := p
  obtain ⟨z,w⟩ := q
  obtain ⟨hy,_,hx⟩ := mem_selected.mp hp
  obtain ⟨hz,_,hw⟩ := mem_selected.mp hq
  have yz : y = z := chain_rank_unique hr hc hpC.2 hqC.2 (hy.trans hz.symm)
  subst z
  have xw : x = w := chain_rank_unique hr hc hpC.1 hqC.1 (hx.trans hw.symm)
  subst w
  rfl

theorem adaptive_bound {rank : X → ℕ} (hr : StrictMono rank)
    {F : Finset (Finset X)} (hf : StrictCover 2 F) (t : ℕ) (k : X → ℕ) :
    (∑ y ∈ seconds rank t, (firsts rank y (k y)).card) ≤ F.card := by
  rw [← selected_card]
  have witness : ∀ p : ↥(selected rank t k), ∃ C : ↥F,
      p.val.2 ∈ C.val ∧ p.val.1 ∈ C.val := by
    intro p
    obtain ⟨C,hC,hp⟩ := (strict_cover_iff.mp hf).2 _ _ (mem_selected.mp p.property).2.1
    exact ⟨⟨C,hC⟩,hp⟩
  let f := fun p => Classical.choose (witness p)
  have hit : ∀ p, p.val.2 ∈ (f p).val ∧ p.val.1 ∈ (f p).val :=
    fun p => Classical.choose_spec (witness p)
  apply Finset.card_le_card_of_injective (f := f)
  intro p q e
  apply Subtype.ext
  apply selected_unique hr (hf.1 _ (f p).property) p.property q.property (hit p)
  rw [e]
  exact hit q

/-- The maximum includes the harmless option s=t, which always gives zero
for strict pairs. This also handles t=0. -/
def best (rank : X → ℕ) (y : X) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup (fun s => (firsts rank y s).card)

theorem adaptive_max_bound {rank : X → ℕ} (hr : StrictMono rank)
    {F : Finset (Finset X)} (hf : StrictCover 2 F) (t : ℕ) :
    (∑ y ∈ seconds rank t, best rank y t) ≤ F.card := by
  have existsBest (y : X) : ∃ s, best rank y t = (firsts rank y s).card := by
    obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_sup (Finset.range (t+1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩ (fun s => (firsts rank y s).card)
    exact ⟨s,hs⟩
  let k := fun y => Classical.choose (existsBest y)
  have h : ∀ y, best rank y t = (firsts rank y (k y)).card :=
    fun y => Classical.choose_spec (existsBest y)
  exact (Finset.sum_congr rfl (fun y _ => h y)).le.trans (adaptive_bound hr hf t k)

def ordinaryAt (rank : X → ℕ) (t : ℕ) : ℕ :=
  (Finset.range (t + 1)).sup (fun s => (selected rank t (fun _ => s)).card)

def adaptiveAt (rank : X → ℕ) (t : ℕ) : ℕ :=
  ∑ y ∈ seconds rank t, best rank y t

theorem ordinary_le_adaptive (rank : X → ℕ) (t : ℕ) :
    ordinaryAt rank t ≤ adaptiveAt rank t := by
  apply Finset.sup_le_iff.mpr
  intro s hs
  rw [selected_card]
  apply Finset.sum_le_sum
  exact fun _ _ => Finset.le_sup (f := fun i => (firsts rank _ i).card) hs

/-- At this second rank there is no improvement exactly when a single
first rank maximizes the count in every fiber. Ties are allowed. -/
theorem equal_iff_common (rank : X → ℕ) (t : ℕ) :
    ordinaryAt rank t = adaptiveAt rank t ↔
    ∃ s ≤ t, ∀ y ∈ seconds rank t, (firsts rank y s).card = best rank y t := by
  constructor
  · intro eq
    obtain ⟨s,hs,hpeak⟩ := Finset.exists_mem_eq_sup (Finset.range (t+1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t)⟩
      (fun s => (selected rank t (fun _ => s)).card)
    refine ⟨s, Nat.le_of_lt_succ (Finset.mem_range.mp hs), ?_⟩
    have e := hpeak.symm.trans eq
    rw [selected_card] at e
    have bound (y : X) (_ : y ∈ seconds rank t) :
        (firsts rank y s).card ≤ best rank y t :=
      Finset.le_sup (f := fun i => (firsts rank y i).card) hs
    exact (Finset.sum_eq_sum_iff_of_le bound).mp e
  · rintro ⟨s,hs,h⟩
    apply le_antisymm (ordinary_le_adaptive rank t)
    apply Finset.le_sup_of_le (b := s) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))
    rw [selected_card]
    exact (Finset.sum_congr rfl h).ge

/-- Maximize over attained second ranks. Any other second rank gives zero. -/
def largestLayer (rank : X → ℕ) : ℕ :=
  Finset.univ.sup (fun y => ordinaryAt rank (rank y))

def adaptiveMaximum (rank : X → ℕ) : ℕ :=
  Finset.univ.sup (fun y => adaptiveAt rank (rank y))

theorem every_profile_le {rank : X → ℕ} (hr : StrictMono rank) (s t : ℕ) :
    (selected rank t (fun _ => s)).card ≤ largestLayer rank := by
  rcases (selected rank t (fun _ => s)).eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simp [h]
  obtain ⟨ht,hlt,hs⟩ := mem_selected.mp hp
  have st : s < t := hs ▸ ht ▸ hr hlt
  apply Finset.le_sup_of_le (b := p.1) (Finset.mem_univ _)
  rw [ht]
  exact Finset.le_sup (f := fun i => (selected rank t (fun _ => i)).card)
    (Finset.mem_range.mpr (Nat.lt_succ_of_lt st))

/-- All finite chains together supply at least one cover, even if
there are no strict pairs. Hence the infimum really is a minimum. -/
theorem minimum_attained :
    ∃ F : Finset (Finset X), StrictCover 2 F ∧
      F.card = sInf {m : ℕ | ∃ G : Finset (Finset X), StrictCover 2 G ∧ G.card = m} := by
  let F := (Finset.univ : Finset X).powerset.filter Chain
  have hf : StrictCover 2 F := by
    apply strict_cover_iff.mpr
    refine ⟨fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
    intro x y h
    have hc : Chain ({x,y} : Finset X) := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl le_rfl
      · exact Or.inl h.le
      · exact Or.inr h.le
      · exact Or.inl le_rfl
    exact ⟨{x,y},Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hc⟩, by simp, by simp⟩
  exact Nat.sInf_mem (s := {m : ℕ | ∃ G : Finset (Finset X), StrictCover 2 G ∧ G.card = m})
    ⟨F.card,F,hf,rfl⟩

/-- The exact finite lower bounds M₂ ≤ adaptive maximum ≤ N₂. -/
theorem sandwich {rank : X → ℕ} (hr : StrictMono rank) :
    largestLayer rank ≤ adaptiveMaximum rank ∧
    adaptiveMaximum rank ≤
      sInf {m : ℕ | ∃ G : Finset (Finset X), StrictCover 2 G ∧ G.card = m} := by
  constructor
  · apply Finset.sup_le_iff.mpr
    intro y hy
    exact Finset.le_sup_of_le (b := y) hy (ordinary_le_adaptive rank (rank y))
  · obtain ⟨F,hf,hmin⟩ := minimum_attained (X := X)
    rw [← hmin]
    apply Finset.sup_le_iff.mpr
    exact fun y _ => adaptive_max_bound hr hf (rank y)

#print axioms ordinary_le_adaptive
#print axioms equal_iff_common
#print axioms every_profile_le
#print axioms minimum_attained
#print axioms sandwich
#print axioms strict_cover_iff
#print axioms chain_rank_unique
#print axioms mem_selected
#print axioms selected_card
#print axioms selected_unique
#print axioms adaptive_bound
#print axioms adaptive_max_bound
end
end Adaptive
