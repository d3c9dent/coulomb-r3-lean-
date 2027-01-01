import CoulombR12.AnchorFlight.Actual

/-! One large-N threshold funds the primitive error, the logarithmic weight substitution and both distance tests. Initialization preserves the relative phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

def rate (cal : Calibration B.toVlasovBackground) (M : ℝ) :=
  Coordinates.gain (cost cal M) * (2+B.L0)

lemma rate_pos (cal : Calibration B.toVlasovBackground) (mp : 0 ≤ M) : 0 < rate cal M := by
  unfold rate Coordinates.gain
  positivity [cost_nn cal mp,B.hL0]

def cap (cal : Calibration B.toVlasovBackground) (Z : ℝ) := 1+Z+cal.theta

structure Paid (w : Coordinates.Range) (cal : Calibration B.toVlasovBackground)
    (A Z M χ δ μ : ℝ) (n : ℕ) : Prop where
  sizes : Sizes χ δ μ
  ap : 0 < A
  zn : 0 ≤ Z
  small : R (2*χ) n ≤ 1
  err : error w χ n ≤ R (2*χ) n
  weight : weightCost cal A (2*Z) * Real.log n ≤ (n:ℝ)^(μ-heavy χ δ μ)
  absolute : (n:ℝ)*(4*rate cal M*R (2*χ) n)^2*(n:ℝ)^δ < (n:ℝ)^heavy χ δ μ
  relative : 4*rate cal M*R (2*χ) n*(1+M) < cal.c*(n:ℝ)^(-(1/3:ℝ))

lemma paid (w : Coordinates.Range) (cal : Calibration B.toVlasovBackground)
    (M : ℝ) (a : Sizes χ δ μ) (ap : 0 < A) (zn : 0 ≤ Z) :
    ∀ᶠ n : ℕ in atTop, Paid w cal A Z M χ δ μ n := by
  have l : -(1/2:ℝ)+χ < -(1/2:ℝ)+2*χ := by linarith only [a.positive]
  filter_upwards [a.absolute (4*rate cal M),a.relative cal (4*rate cal M) M,
    a.payment cal ap (show 0 ≤ 2*Z by positivity),
    Anchor.pay l (2*(1+1+2*(bulkK0 w.β:ℝ))),eventually_ge_atTop (1:ℕ)] with n v u t y nn
  refine ⟨a,ap,zn,Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast nn) (by linarith [a.tiny]),?_,t,v,u⟩
  unfold error Restore.restFee R
  rw [←mul_assoc]
  exact y.le

variable (d : Data w B A χ P) (h : Peak cal e F M δ s)
  (b : Paid w cal A Z M χ δ μ n)
  (bd : ‖recorded P e.left e.right s‖ ≤ Z)
  (start : ‖x-recorded P e.left e.right s‖ ≤ R (2*χ) n)
  (same : Anchor.sep x = Anchor.sep (recorded P e.left e.right s))

include d h b bd start same in
lemma init : Init n (cap cal Z) x := by
  have ph := d.actual.ph
  have hp := F.p_pos
  have qp := F.hQ
  have zp := b.zn
  have t := cal.tp
  have u : ‖Anchor.sep x‖ = P.r e.left e.right s := by rw [same];rfl
  refine ⟨ph.positive,by unfold cap;linarith,?_,u.symm ▸ F.hsep _ h.date,?_⟩
  · exact (norm_le_norm_sub_add x (recorded P e.left e.right s)).trans
      ((add_le_add (start.trans b.small) bd).trans (le_add_of_nonneg_right t.le))
  rw [u,←ph.size]
  calc
    _ ≤ P.N⁻¹ * F.p⁻¹ := mul_le_mul_of_nonneg_left (by
      simpa only [one_div] using one_div_le_one_div_of_le hp (F.minimum s h.date)) (inv_nonneg.mpr P.hN.le)
    _ = pulseTheta P.N F.p F.Q * F.Q^2 := by unfold pulseTheta;field_simp
    _ ≤ cal.theta * 1 := mul_le_mul h.deflection
      (pow_le_one₀ qp.le F.hQ1) (by positivity) t.le
    _ ≤ _ := by unfold cap;linarith

include d h b bd in
lemma room (qp : P.N^(-(1/3:ℝ)) ≤ F.Q)
    (big : P.N^μ ≤ bulkWeight P B.T A e.left e.right) (ht : t ∈ Icc 0 P.t₁) :
    4 * (rate cal M * R (2*χ) n * |t-s|) < P.r e.left e.right t := by
  have l : F.p ≤ 2*Z := by
    refine (F.minimum _ h.date).trans ?_
    let y := recorded P e.left e.right s
    exact (norm_sub_le y.1.1 y.2.1).trans
      ((add_le_add ((norm_fst_le y.1).trans ((norm_fst_le y).trans bd))
      ((norm_fst_le y.2).trans ((norm_snd_le y).trans bd))).trans_eq (two_mul Z).symm)
  have ph := d.actual.ph
  have g := h.strong b.ap (ph.size.symm ▸ d.nn) l (ph.size.symm ▸ b.weight) big
  rw [←mul_assoc,←mul_assoc,←ph.size]
  exact h.slack b.sizes (ph.size.symm ▸ d.one) qp g (by positivity [rate_pos cal h.mp])
    (ph.size.symm ▸ b.absolute) (ph.size.symm ▸ b.relative) ht

end
end CoulombR12.AnchorFlight
