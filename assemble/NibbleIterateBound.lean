import NibbleStep
import NibbleLoad

/-! A uniform positive pair threshold at each finite depth.
Singletons cover the final remainder and repeated edges cost only once. -/
noncomputable section
namespace Dasef.Nibble
open Finset Real
open scoped Classical

private theorem combine {E V : Type} (B : E → Finset V) (S : Finset V) (X Y : Finset E)
    (h : left B S X ⊆ Y.biUnion B) : S ⊆ (X ∪ Y).biUnion B := by
  intro v hv
  by_cases he : v ∈ X.biUnion B
  · obtain ⟨i,hi,hv⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i,mem_union_left _ hi,hv⟩
  obtain ⟨i,hi,hv⟩ := mem_biUnion.mp (h (mem_sdiff.mpr ⟨hv,he⟩))
  exact mem_biUnion.mpr ⟨i,mem_union_right _ hi,hv⟩

theorem iterate_bound (h : Step) (s : ℕ) (τ ρ a : ℝ) (ht : 0 < τ) (hρ : exp (-τ) < ρ)
    (ha : 0 < a) (he : τ + a * ρ = a) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {E V : Type} [Fintype E] [Fintype V] (B : E → Finset V) (S : Finset V)
          (w : E → ℝ) (κ : ℝ), 0 ≤ κ → κ ≤ K →
        (∀ i, (B i).card ≤ s) → (∀ v, ∃ i, B i = {v}) → Regular B S w κ →
        ∃ X : Finset E, (X.card : ℝ) ≤ (a + ρ ^ m * s) * ∑ i, w i ∧ S ⊆ X.biUnion B := by
  induction m with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro E V _ _ B S w κ _ _ hsize hsing hw
    choose p hp using hsing
    refine ⟨S.image p,?_,?_⟩
    · calc
        _ ≤ (S.card : ℝ) := Nat.cast_le.mpr card_image_le
        _ ≤ (s : ℝ) * ∑ i, w i := card_le_mass B S w hw hsize
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by rw [pow_zero,one_mul]; exact le_add_of_nonneg_left ha.le)
          (sum_nonneg fun i _ => hw.nonneg i)
    intro v hv
    refine mem_biUnion.mpr ⟨p v,mem_image_of_mem p hv,?_⟩
    rw [hp v]
    exact mem_singleton_self _
  | succ m ih =>
    obtain ⟨K,hK,prev⟩ := ih
    obtain ⟨K₀,hK₀,once⟩ := h s τ ρ ht hρ
    have hc : 0 < exp (τ * s) := exp_pos _
    refine ⟨min K₀ (K / exp (τ * s)),lt_min hK₀ (div_pos hK hc),?_⟩
    intro E V _ _ B S w κ hk hk' hsize hsing hw
    have hp := (exp_pos _).trans hρ
    have hn : 0 ≤ a + ρ ^ m * (s : ℝ) := by positivity
    obtain ⟨X,b,hb,hX⟩ :=
      once B S w κ _ hk (hk'.trans (min_le_left _ _)) hn hsize hsing hw
    have hnext : exp (τ * s) * κ ≤ K := by
      rw [mul_comm]
      exact (le_div_iff₀ hc).mp (hk'.trans (min_le_right _ _))
    obtain ⟨Y,hY,hcover⟩ :=
      prev B (left B S X) b _ (mul_nonneg hc.le hk) hnext hsize hsing hb
    refine ⟨X ∪ Y,?_,combine B S X Y hcover⟩
    calc
      _ ≤ (X.card : ℝ) + (Y.card : ℝ) := by exact_mod_cast card_union_le X Y
      _ ≤ (X.card : ℝ) + (a + ρ ^ m * s) * ∑ i, b i := add_le_add le_rfl hY
      _ ≤ (τ + (a + ρ ^ m * s) * ρ) * ∑ i, w i := hX
      _ = _ := by rw [cost_identity a τ ρ he]

#print axioms iterate_bound
end Dasef.Nibble
