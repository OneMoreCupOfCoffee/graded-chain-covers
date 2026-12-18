import Fractional
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
All three costs for one arbitrary finite partially ordered set.
The maximum is over whole rank vectors. A certificate given by
one chain has to cover the entire strict tuple.
-/

namespace History
open FlagWords Finset
open scoped Classical
noncomputable section
universe u v
variable {X : Type u} [PartialOrder X] {r : ℕ}

def minimum (r : ℕ) (X : Type u) [PartialOrder X] : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset X), StrictCover r F ∧ F.card = m}

def costs (r : ℕ) (X : Type u) [PartialOrder X] : Set ℝ :=
  {v : ℝ | ∃ (F : Finset (Finset X)) (w : ↥F → ℝ),
      Fractional.Covers r (fun c : ↥F => c.val) w ∧ ∑ c, w c = v}

def relaxed (r : ℕ) (X : Type u) [PartialOrder X] : ℝ :=
  sInf (costs r X)

theorem feasible_unit {F : Finset (Finset X)} (hf : StrictCover r F) :
    (F.card : ℝ) ∈ costs r X := by
  refine ⟨F,fun _ => 1,⟨fun c => hf.1 c.val c.property,fun _ => zero_le_one,?_⟩,by simp⟩
  intro x hx
  obtain ⟨C,hC,hxC⟩ := hf.2 ⟨x,hx⟩
  let c : ↥F := ⟨C,hC⟩
  have hit : ∀ j, x j ∈ c.val := hxC
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun i : ↥F => if ∀ j, x j ∈ i.val then (1 : ℝ) else 0)
      (fun i _ => by split <;> simp) (mem_univ c))
  simp [hit]

theorem cost_nonneg : BddBelow (costs r X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,w,h,rfl⟩
  exact sum_nonneg (fun i _ => h.2.1 i)

theorem minimum_le {F : Finset (Finset X)} (hf : StrictCover r F) :
    minimum r X ≤ F.card := Nat.sInf_le ⟨F,hf,rfl⟩

variable [Fintype X]

theorem attained (r : ℕ) (X : Type u) [PartialOrder X] [Fintype X] :
    ∃ F : Finset (Finset X), StrictCover r F ∧ F.card = minimum r X := by
  let F := (univ : Finset X).powerset.filter Chain
  have hf : StrictCover r F := by
    refine ⟨fun _ h => (mem_filter.mp h).2,?_⟩
    intro x
    let C := univ.image x.val
    have hc : Chain C := by
      intro a ha b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact (le_total i j).imp (fun h => x.property.monotone h)
        (fun h => x.property.monotone h)
    exact ⟨C,mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hc⟩,
      fun j => mem_image_of_mem x.val (mem_univ j)⟩
  exact Nat.sInf_mem (s := {m : ℕ | ∃ G : Finset (Finset X), StrictCover r G ∧ G.card = m})
    ⟨F.card,F,hf,rfl⟩

theorem min_mem : (minimum r X : ℝ) ∈ costs r X := by
  obtain ⟨F,hF,e⟩ := attained r X
  rw [← e]
  exact feasible_unit hF

theorem relaxed_le : relaxed r X ≤ minimum r X :=
  csInf_le cost_nonneg min_mem

def layer (rank : X → ℕ) (m : Fin r → ℕ) : Finset (Fin r → X) :=
  univ.filter fun x => StrictMono x ∧ ∀ j, rank (x j) = m j

theorem mem_layer {rank : X → ℕ} {m : Fin r → ℕ} {x : Fin r → X} :
    x ∈ layer rank m ↔ StrictMono x ∧ ∀ j, rank (x j) = m j := by
  simp only [layer,mem_filter,mem_univ,true_and]

def largest (r : ℕ) (rank : X → ℕ) : ℕ :=
  (univ : Finset (Fin r → X)).sup (fun x => (layer rank (rank ∘ x)).card)

theorem layer_le (rank : X → ℕ) (m : Fin r → ℕ) :
    (layer rank m).card ≤ largest r rank := by
  rcases (layer rank m).eq_empty_or_nonempty with empty|⟨x,hx⟩
  · rw [empty,card_empty]
    exact Nat.zero_le _
  have e : rank ∘ x = m := funext (mem_layer.mp hx).2
  exact le_sup_of_le (b := x) (mem_univ _) (by rw [e])

theorem max_profile [Nonempty X] (r : ℕ) (rank : X → ℕ) :
    ∃ m : Fin r → ℕ, (layer rank m).card = largest r rank := by
  obtain ⟨x,_,h⟩ := Finset.exists_mem_eq_sup (univ : Finset (Fin r → X)) univ_nonempty
    (fun x => (layer rank (rank ∘ x)).card)
  exact ⟨rank ∘ x,h.symm⟩

theorem layer_weight {I : Type v} [Fintype I] {C : I → Finset X} {w : I → ℝ}
    (h : Fractional.Covers r C w) {rank : X → ℕ} (hr : StrictMono rank)
    (m : Fin r → ℕ) : ((layer rank m).card : ℝ) ≤ ∑ i, w i := by
  refine Fractional.packing (layer rank m) w h.2.1 (fun x i => ∀ j, x j ∈ C i) ?_ ?_
  · exact fun x hx => h.2.2 x (mem_layer.mp hx).1
  · intro i x hx y hy hxC hyC
    funext j
    exact Adaptive.chain_rank_unique hr (h.1 i) (hxC j) (hyC j)
      (((mem_layer.mp hx).2 j).trans ((mem_layer.mp hy).2 j).symm)

theorem layer_relaxed {rank : X → ℕ} (hr : StrictMono rank) (m : Fin r → ℕ) :
    ((layer rank m).card : ℝ) ≤ relaxed r X := by
  apply le_csInf ⟨_,min_mem⟩
  rintro _ ⟨_,w,h,rfl⟩
  exact layer_weight h hr m

theorem sandwich [Nonempty X] {rank : X → ℕ} (hr : StrictMono rank) (r : ℕ) :
    (largest r rank : ℝ) ≤ relaxed r X ∧ relaxed r X ≤ minimum r X := by
  obtain ⟨m,e⟩ := max_profile r rank
  rw [← e]
  exact ⟨layer_relaxed hr m,relaxed_le⟩

#print axioms feasible_unit
#print axioms cost_nonneg
#print axioms minimum_le
#print axioms attained
#print axioms min_mem
#print axioms relaxed_le
#print axioms mem_layer
#print axioms layer_le
#print axioms max_profile
#print axioms layer_weight
#print axioms layer_relaxed
#print axioms sandwich

end
end History
