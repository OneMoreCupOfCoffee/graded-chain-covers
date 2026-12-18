import Shift

/-!
Transport one fixed part of a maximizing layer. All translated
histograms have the same profile and the map is injective there.
-/
namespace Shell
open Types Finset
open scoped Classical
noncomputable section
variable {X J : Type} [Fintype X] {n K t Z L : ℕ} {R : X → J → ℕ}
  {c d : X → ℕ} {z : X → ℤ} {p : ℤ} {u : J → ℕ}

theorem profile_change [DecidableEq J] (j : J)
    (h : changed z p c d)
    (moment : ∀ k, (∑ x, (z x : ℝ) * R x k) = if j = k then -(L:ℝ) else 0) (k : J) :
    (profile R d k : ℝ) - profile R c k = (p : ℝ)*(if j = k then -(L:ℝ) else 0) := by
  have eq := sum_change h (fun x => (R x k : ℝ))
  rw [moment] at eq
  simpa only [profile,Nat.cast_sum,Nat.cast_mul] using eq

structure Travel (R : X → J → ℕ) (n : ℕ) (u v : J → ℕ) (K t Z L : ℕ)
    (j : J) (z : X → ℤ) (p : ℤ) : Prop where
  sign : p = t ∨ p = -(t:ℤ)
  shift : (v j : ℝ)-u j = -(p:ℝ)*L
  away : ∀ k, k ≠ j → u k = v k
  inj : Set.InjOn (move z p) (shell R n u K t : Set (X → ℕ))
  info : ∀ c ∈ shell R n u K t,
    changed z p c (move z p c) ∧
    close ((n:ℝ)/Fintype.card X) (13*K^3*(t:ℝ)) (move z p c) ∧
    move z p c ∈ layer R n v ∧
    (1-charge (Fintype.card X) Z K)*(mass c : ℝ) ≤ mass (move z p c)

theorem transport [DecidableEq J] (j : J)
    (b : Budget (Fintype.card X) Z K t ((n:ℝ)/Fintype.card X))
    (ne : (shell R n u K t).Nonempty)
    (hz : ∀ x, |(z x : ℝ)| ≤ Z)
    (zero : ∑ x, (z x : ℝ) = 0)
    (moment : ∀ k, (∑ x, (z x : ℝ)*R x k) = if j = k then -(L:ℝ) else 0)
    (fixed : ∀ a d, size a = size d → profile R a = profile R d →
        (∑ x, (z x : ℝ)*a x) = ∑ x, (z x : ℝ)*d x) :
    ∃ p v, Travel R n u v K t Z L j z p := by
  obtain ⟨a,ha⟩ := ne
  let g (c : X → ℕ) := ∑ x, (z x : ℝ)*c x
  have facts (c) (hc : c ∈ shell R n u K t) := mem_layer.mp (mem_shell.mp hc).1
  obtain ⟨p,sg,nonpos⟩ : ∃ p : ℤ, (p = t ∨ p = -(t:ℤ)) ∧ (p:ℝ)*g a ≤ 0 := by
    rcases le_total (g a) 0 with e | e
    · exact ⟨t,Or.inl rfl,mul_nonpos_of_nonneg_of_nonpos (by positivity) e⟩
    · exact ⟨-(t:ℤ),Or.inr rfl,mul_nonpos_of_nonpos_of_nonneg (by simp) e⟩
  have abs : |(p : ℝ)| = t := by rcases sg with h|h <;> simp [h]
  have tr (c) (hc : c ∈ shell R n u K t) := slide b hz abs (centered hc)
  have pc (c) (hc : c ∈ shell R n u K t) (k : J) :
      (profile R (move z p c) k : ℝ) - u k = (p:ℝ)*(if j=k then -(L:ℝ) else 0) := by
    have e := profile_change j (tr c hc).1 moment k
    rw [(facts c hc).2] at e
    exact e
  refine ⟨p, profile R (move z p a),sg,?_,?_,?_,?_⟩
  · rw [pc a ha,ite_eq_left rfl,mul_neg,neg_mul]
  · intro k hk
    have e := pc a ha k
    rw [ite_eq_right hk.symm,mul_zero,sub_eq_zero] at e
    exact_mod_cast e.symm
  · intro c hc d hd eq
    funext x
    have e := (tr c hc).1 x
    rw [eq] at e
    have q : (c x : ℝ) = d x := by linarith only [e,(tr d hd).1 x]
    exact_mod_cast q
  · intro c hc
    obtain ⟨change,near,jump⟩ := tr c hc
    have st := size_eq change zero
    refine ⟨change,near,mem_layer.mpr ⟨st.trans (facts c hc).1,?_⟩,
      mass_bound c _ b st ?_ jump near⟩
    · funext k
      have e : (profile R (move z p c) k : ℝ) = profile R (move z p a) k := by
        linarith only [pc c hc k,pc a ha k]
      exact_mod_cast e
    · have e : g c = g a := fixed _ _ ((facts c hc).1.trans (facts a ha).1.symm)
        ((facts c hc).2.trans (facts a ha).2.symm)
      unfold changed at change
      simp only [change,mul_assoc,← mul_sum]
      rw [show (∑ x, (z x : ℝ)*c x) = g a from e]
      exact nonpos

#print axioms profile_change
#print axioms transport
end
end Shell
