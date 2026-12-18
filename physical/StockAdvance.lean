import StockRead

/-! The remainder predicate means precisely that the ordered physical
moves have produced the desired marker letters. The compatibility part
of the gate rules out changes at sites carrying unrelated letters. -/
namespace Reversal.Stock.Region
open Finset
open scoped Classical
noncomputable section
variable {M X W J D S β : Type} {p q : ℕ} [DecidableEq X]
variable (R : Region M X W) (y : X → W) (ω : MarkerDraw (R.stocks y))

/-- Apply the first n changes to one row. For b=false these are promotions
and for b=true they are demotions. -/
def advance (m : M) (b : Bool) (n : ℕ) (x : X) : W :=
  if x ∈ R.stocks y (m,b) \ remaining (ω (m,b)) n then R.letter m (!b) else y x

theorem advance_zero (m : M) (b : Bool) : R.advance y ω m b 0 = y := by
  funext x
  simp [advance,remaining_zero]

theorem advance_source (m : M) (b : Bool) (n : ℕ) :
    R.stocks (R.advance y ω m b n) (m,b) = remaining (ω (m,b)) n := by
  ext x
  rw [R.stock_mem,advance]
  by_cases hx : x ∈ remaining (ω (m,b)) n
  · have stock : x ∈ R.stocks y (m,b) := (mem_filter.mp hx).1
    rw [R.stock_mem] at stock
    simp [hx,stock.1,stock.2]
  by_cases inStock : x ∈ R.stocks y (m,b)
  · simp [inStock,hx,(R.distinct m b).symm]
  simp only [notMem_sdiff_of_notMem_left inStock,ite_false,← R.stock_mem]
  exact iff_of_false inStock hx

theorem advance_target (m : M) (b : Bool) (n : ℕ) :
    R.stocks (R.advance y ω m b n) (m,!b) =
      R.stocks y (m,!b) ∪ (R.stocks y (m,b) \ remaining (ω (m,b)) n) := by
  ext x
  rw [mem_union,R.stock_mem,R.stock_mem,advance]
  split
  next changed =>
    have loc := ((R.stock_mem _ _ _ _).mp (mem_sdiff.mp changed).1).1
    simp [changed,loc]
  next keep => simp [keep]

variable {R y} {target : X → W} {source : M → Bool} {steps : M → ℕ} {gate : Prop}

theorem hit_iff :
    (R.event target y source steps gate).hit ω ↔
      gate ∧ ∀ m, remaining (ω (m,source m)) (steps m) = R.stocks target (m,source m) := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,fun m => by simpa [event] using h (m,source m)⟩
  rintro ⟨g,h⟩
  refine ⟨g,?_⟩
  rintro ⟨m,b⟩
  by_cases eq : b = source m
  · subst b
    simpa [event] using h m
  simp [event,eq,remaining_zero]

theorem physical_iff :
    (R.Compatible target y source ∧
      ∀ m, remaining (ω (m,source m)) (steps m) = R.stocks target (m,source m)) ↔
    ∀ m, ∀ x ∈ R.sites m, R.advance y ω m (source m) (steps m) x = target x := by
  constructor
  · rintro ⟨comp,atEnd⟩ m x hx
    simp only [advance,atEnd,mem_sdiff,R.stock_mem]
    rcases comp m x hx with same|⟨old,new⟩
    · simp [same]
    simp [old,new,hx,(R.distinct m (source m)).symm]
  intro h
  constructor
  · intro m x hx
    have e := h m x hx
    rw [advance] at e
    split at e
    next used => exact Or.inr ⟨((R.stock_mem _ _ _ _).mp (mem_sdiff.mp used).1).2,e.symm⟩
    exact Or.inl e
  intro m
  rw [← R.advance_source y ω m (source m) (steps m)]
  ext x
  rw [R.stock_mem,R.stock_mem]
  by_cases hx : x ∈ R.sites m
  · rw [h m x hx]
  simp [hx]

def realEvent (R : Region M X W) (target y : X → W) (source : M → Bool) (steps : M → ℕ)
    (gate : Prop) : MarkerEvent (M × Bool) X :=
  R.event target y source steps (gate ∧ R.Enough y source steps ∧ R.Compatible target y source)

theorem real_hit_iff :
    (R.realEvent target y source steps gate).hit ω ↔
      gate ∧ R.Enough y source steps ∧
      ∀ m, ∀ x ∈ R.sites m, R.advance y ω m (source m) (steps m) x = target x := by
  rw [realEvent,hit_iff,← physical_iff,and_assoc,and_assoc]

theorem real_observed_of_allowed {r : Frame M J X W p q} (ok : R.Fits r target source)
    {e : Ends p q β D S} {σ : RowMap J β p q} {w : Slot J p q → D × S}
    (hy : r.allowed e σ w y) (hg : gate) :
    observed r y (R.stocks y) (R.realEvent target y source r.steps gate) :=
  observed_of_allowed ok hy ⟨hg,ok.enough hy,ok.compatible hy.1⟩

#print axioms advance_zero
#print axioms advance_source
#print axioms advance_target
#print axioms hit_iff
#print axioms physical_iff
#print axioms real_hit_iff
#print axioms real_observed_of_allowed
end
end Reversal.Stock.Region
