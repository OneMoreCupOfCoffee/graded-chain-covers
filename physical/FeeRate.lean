import ExponentCost
import Growth

/-! Growth estimates for the six deterministic injection deductions.
All rates here have second exponent zero. The two-scale inputs may
already incorporate a lower bound on the second parameter depending on
the first. No constant is allowed to grow with either parameter. -/
namespace Tickets.Deck.Space
open Finset Reversal Simultaneous PowerRate
open scoped Classical
noncomputable section

private theorem tagRate {f : Idx → ℝ} {a b c d : ℤ}
    (h : Growth f a b) (ha : a = c) (hb : b = d) : Growth f c d := by
  rwa [← ha,← hb]

variable {θ cap tol rem : Idx → ℝ}

theorem mean_error_rate (ht : Growth θ (-48) 0) (he : Growth tol (-48) 0)
    (hrem : Growth rem (-141) 0) :
    Growth (fun i => meanError (θ i) (tol i) (rem i)) (-141) 0 := by
  have h : Growth (fun i => 2*(θ i)^2 * tol i) (-144) 0 :=
    tagRate (((Growth.const 2).mul (ht.pow 2)).mul he) (by decide) (by decide)
  exact hrem.add (h.raiseTo (-141) (by decide))

theorem entry_error_rate (γ : ℝ) (ht : Growth θ (-48) 0) (hc : Growth cap 1 0)
    (hrem : Growth rem (-141) 0) :
    Growth (fun i => entryError γ (θ i) (cap i) (rem i)) (-94) 0 := by
  have h : Growth (fun i => 4*(cap i)^2 + 2*γ) 2 0 :=
    ((Growth.const 4).mul (hc.pow 2)).add ((Growth.const (2*γ)).raiseTo 2 (by decide))
  exact (hrem.raiseTo (-94) (by decide)).add (((ht.pow 2).mul h).div_const 2)

theorem entry_rate (γ : ℝ) (ht : Growth θ (-48) 0) (hc : Growth cap 1 0)
    (hrem : Growth rem (-141) 0) :
    Growth (fun i => entryCap γ (θ i) (cap i) (rem i)) (-47) 0 := by
  have h : Growth (fun i => 2*θ i*cap i) (-47) 0 :=
    tagRate (((Growth.const 2).mul ht).mul hc) (by decide) (by decide)
  exact h.add ((entry_error_rate γ ht hc hrem).raiseTo (-47) (by decide))

set_option maxHeartbeats 500000 in
theorem loss_rate {f δ H : Idx → ℝ} (hf : Growth f (-32) 0)
    (hd : Growth δ (-47) 0) (hh : Growth H (-79) 0) :
    Growth (fun i => loss (f i) (δ i) (H i)) (-126) 0 := by
  have h : Growth (fun i => (f i + δ i)*(δ i)^2) (-126) 0 :=
    tagRate ((hf.add (hd.raiseTo (-32) (by decide))).mul (hd.pow 2)) (by decide) (by decide)
  have sqH : Growth (fun i => H i ^ 2) (-158) 0 :=
    tagRate (hh.pow 2) (by norm_num) (by decide)
  exact tagRate ((Growth.const 20).mul (h.add (sqH.raiseTo (-126) (by decide))))
    (by norm_num) (by decide)

variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}
  {K N : Idx → ℕ} {τ : Idx → Fin r → ℝ}

set_option maxHeartbeats 500000 in
theorem linear_rate (A : Deck rank r) (γ : ℝ)
    (hk : Growth (fun i => (K i:ℝ)) 128 0)
    (hn : Growth (fun i => (N i:ℝ)⁻¹) (-160) 0)
    (ht : Growth θ (-48) 0) (hτ : ∀ j, Growth (fun i => τ i j) 1 0) :
    Growth (fun i => linearCap A (K i) (N i) γ (θ i) (τ i)) (-128) 0 := by
  have h : Growth (fun i => |γ*θ i| * K i) 80 0 :=
    tagRate (((Growth.const γ).mul ht).abs.mul hk) (by decide) (by decide)
  have total : Growth (fun i => ∑ k, ∑ j,
      |slope A k j| * (τ i j + |γ*θ i| * K i)) 80 0 :=
    Growth.sum univ (fun k i => ∑ j,
      |slope A k j| * (τ i j + |γ*θ i| * K i)) fun k _ =>
      Growth.sum univ (fun j i => |slope A k j| * (τ i j + |γ*θ i| * K i)) fun j _ =>
        tagRate ((Growth.const |slope A k j|).mul (((hτ j).raiseTo 80 (by decide)).add h))
          (by norm_num) (by decide)
  exact tagRate ((ht.abs.mul total).over (g := fun i => (N i:ℝ)) hn) (by decide) (by decide)

theorem paired_rate (A : Deck rank r)
    (hk : Growth (fun i => (K i:ℝ)) 128 0)
    (hn : Growth (fun i => (N i:ℝ)⁻¹) (-160) 0)
    (ht : Growth θ (-48) 0) (hτ : ∀ j, Growth (fun i => τ i j) 1 0) :
    Growth (fun i => (∑ j, |θ i| * K i * (∑ k, |slope A k j|) * τ i j) / N i)
      (-79) 0 := by
  have total : Growth (fun i => ∑ j, |θ i| * K i * (∑ k, |slope A k j|) * τ i j) 81 0 :=
    Growth.sum univ (fun j i => |θ i| * K i * (∑ k, |slope A k j|) * τ i j) fun j _ =>
      tagRate (((ht.abs.mul hk).mul (Growth.const (∑ k, |slope A k j|))).mul (hτ j))
        (by decide) (by decide)
  exact tagRate (total.over (g := fun i => (N i:ℝ)) hn) (by decide) (by decide)

set_option maxHeartbeats 1400000 in
theorem fee_rate (A : Deck rank r) (γ : ℝ) (K N : Idx → ℕ)
    (θ cap tol rem : Idx → ℝ) (τ : Idx → Fin r → ℝ)
    (hk : Growth (fun i => (K i:ℝ)) 128 0)
    (hn : Growth (fun i => (N i:ℝ)⁻¹) (-160) 0)
    (ht : Growth θ (-48) 0) (hc : Growth cap 1 0)
    (he : Growth tol (-48) 0) (hrem : Growth rem (-141) 0)
    (hτ : ∀ j, Growth (fun i => τ i j) 1 0) :
    Growth (fun i => feeCap A (K i) (N i) γ (θ i) (cap i) (tol i) (rem i) (τ i))
      (-13) 0 := by
  let p := fun i => (r:ℝ) * K i
  let f := fun i => p i / N i
  let μ := fun i => meanError (θ i) (tol i) (rem i)
  let α := fun i => entryError γ (θ i) (cap i) (rem i)
  let δ := fun i => entryCap γ (θ i) (cap i) (rem i)
  let H := fun i => linearCap A (K i) (N i) γ (θ i) (τ i) + μ i + 4*f i*δ i
  let D := fun i => 2*(N i:ℝ)
  have hp : Growth p 128 0 := tagRate ((Growth.const (r:ℝ)).mul hk) (by decide) (by decide)
  have hf : Growth f (-32) 0 :=
    tagRate (hp.over (g := fun i => (N i:ℝ)) hn) (by decide) (by decide)
  have hm : Growth μ (-141) 0 := mean_error_rate ht he hrem
  have ha : Growth α (-94) 0 := entry_error_rate γ ht hc hrem
  have hd : Growth δ (-47) 0 := entry_rate γ ht hc hrem
  have hh : Growth H (-79) 0 :=
    (((linear_rate A γ hk hn ht hτ).raiseTo (-79) (by decide)).add
      (hm.raiseTo (-79) (by decide))).add
        (tagRate (((Growth.const 4).mul hf).mul hd) (by decide) (by decide))
  have hD : Growth (fun i => (D i)⁻¹) (-160) 0 := by
    simp only [D,mul_inv]
    exact tagRate ((Growth.const (2:ℝ)⁻¹).mul hn) (by decide) (by decide)
  have hv : Growth (fun i => 2*(r:ℝ)*K i*θ i) 80 0 :=
    tagRate (((Growth.const (2*(r:ℝ))).mul hk).mul ht) (by decide) (by decide)
  have one := paired_rate A hk hn ht hτ
  have two : Growth (fun i => tol i*(2*(r:ℝ)*K i*θ i)^2/D i) (-48) 0 :=
    tagRate ((he.mul (hv.pow 2)).over (g := D) hD) (by decide) (by decide)
  have pair : Growth (fun i => 2*δ i + α i) (-47) 0 :=
    (tagRate ((Growth.const 2).mul hd) (by norm_num) (by decide)).add
      (ha.raiseTo (-47) (by decide))
  have three : Growth (fun i => (p i)^2*α i*(2*δ i+α i)/D i) (-45) 0 :=
    tagRate ((((hp.pow 2).mul ha).mul pair).over (g := D) hD)
      (by norm_num) (by decide)
  have four : Growth (fun i => p i * μ i) (-13) 0 :=
    tagRate (hp.mul hm) (by decide) (by decide)
  have five : Growth (fun i => 2*p i*(H i)^2) (-30) 0 :=
    tagRate (((Growth.const 2).mul hp).mul (hh.pow 2)) (by decide) (by decide)
  have six : Growth (fun i => (p i)^2*loss (f i) (δ i) (H i)/D i) (-30) 0 :=
    tagRate (((hp.pow 2).mul (loss_rate hf hd hh)).over (g := D) hD) (by decide) (by decide)
  have a := (one.raiseTo (-13) (by decide)).add (two.raiseTo (-13) (by decide))
  have b := (a.add (three.raiseTo (-13) (by decide))).add four
  exact (b.add (five.raiseTo (-13) (by decide))).add (six.raiseTo (-13) (by decide))

#print axioms mean_error_rate
#print axioms entry_error_rate
#print axioms entry_rate
#print axioms loss_rate
#print axioms linear_rate
#print axioms paired_rate
#print axioms fee_rate
end
end Tickets.Deck.Space
