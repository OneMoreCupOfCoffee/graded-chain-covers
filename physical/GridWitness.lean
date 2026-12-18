import UniformHalves
import WordSpan
import SquareLayout
import RareLimit
import ControlTarget

/-! Insert one good grid into the earlier statement. The prepared
table, central level, two bad half sets and every size estimate are
fixed before testing any word or choosing a row permutation. -/
namespace Review
open Finset LocalFlags Reversal Tickets Tickets.Deck Tickets.Deck.Space
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [Nonempty P] {rank : P → ℕ} {r : ℕ}
    {A : Deck rank r} {T s m d S L : ℕ} {a C e κ δ : ℝ}

theorem witness (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 0 < r) (ht : 0 < T) (hs : 12 ≤ s) (hsr : 2*r ≤ s)
    (hm : 0 < m) (hd : 0 < d) (hS : 0 < S) (hl : 0 < L) (hp : 0 < δ)
    (small : ((s^128:ℕ):ℝ)/L ≤ κ)
    (few : (r.choose 2:ℝ)/((s^160:ℕ):ℝ) ≤ a)
    (bill : rowsBill rank r (s^160) T s (1/(s:ℝ)^48) +
      extraBill (Fintype.card (W r P)) r (s^160*(A.D*S)) m s δ ≤ a)
    (ok : SoundAt A s T L S m d C e δ)
    (X : Type) [Fintype X] (n : 0 < Fintype.card X)
    (hsum : s^160*(s^48*d)^2 + r*(s^160*(A.D*S))*m ≤ Fintype.card X)
    (rest : Fintype.card X - s^160*(s^48*d)^2 ≤ (s^48*d)^2)
    (fill : 5*Fintype.card X ≤ 6*s^160*(s^48*d)^2)
    (tiny : 3*(r*(s^160*(A.D*S))*m) ≤ 2*Fintype.card X)
    (span : 2*C ≤ (T:ℝ)*Real.sqrt (Fintype.card X:ℝ))
    (ℓ : Fin r → ℤ) (y : X → W r P) (inc : StrictMono ℓ)
    (word : ∀ j, (∑ x, (rank ((y x).val j):ℤ)) = ℓ j)
    (center : ∀ j, |(ℓ j:ℝ)-Fintype.card X*mean (observable rank j)| ≤ C) :
    Typical A (s^128) e κ a X := by
  have sp : 0 < s := by omega
  have many := row_room hs hsr
  let k := s^160*(A.D*S)
  have pk : 0 < k := Nat.mul_pos (by positivity) (Nat.mul_pos A.pos hS)
  let : NeZero k := ⟨pk.ne'⟩
  let : NeZero S := ⟨hS.ne'⟩
  let : NeZero (s^160) := ⟨by positivity⟩
  obtain ⟨B,h⟩ := grid (X:=X) (β:=Fin (s^160)) (S:=Fin S) (H:=Fin k) A step
      (K:=s^128) (by positivity) ((s^48*d)^2) m (2*T*d) ℓ
      (by simp only [Fintype.card_fin,k]) (by simpa only [Fintype.card_fin] using hsum)
  have cent : ∀ j, |(B.level j:ℝ)-Fintype.card X*mean (observable rank j)| ≤ C := by
    rw [h.level]; exact center
  obtain ⟨I,U,V,hy,hz,hu,hv,bad⟩ := h.usual
    (T:=T) (L:=s) (ξ:=1/(s:ℝ)^48) (δ:=δ) (a:=a)
    (by rw [Fintype.card_fin]; exact many.1)
    (by rw [Fintype.card_fin]; exact fill) n (by positivity) hr hm
    (by positivity) (by positivity) hp (by simpa only [Fintype.card_fin] using bill)
  refine Typical.mk B h (by rw [Fintype.card_fin]; exact many.2) hl small
    (by rw [h.level]; exact inc) y (by rw [h.level]; exact word)
    (by rw [Fintype.card_fin]; exact Nat.mul_pos (Nat.mul_pos hr pk) hm)
    (by rw [Fintype.card_fin]; exact tiny)
    (by rw [Fintype.card_fin]; exact few) (B.rowSplit I) hy hz U V hu hv ?_
  intro π z left right inj
  have good : B.globalOK T s (1/(s:ℝ)^48) δ z :=
    by_contra fun no => (bad z no).elim left right
  have box := B.global_inBox good cent span (by rw [h.width]; exact square_span T fill)
  exact ok X _ _ _ (Fintype.card_fin _) (Fintype.card_fin _) (B.relabel π) ℓ
    (h.relabel π) rest cent z ((B.relabel_globalOK π _ _ _ _ _).mpr good)
    ((B.relabel_inside π z).mpr box) inj

#print axioms witness
end
end Review
