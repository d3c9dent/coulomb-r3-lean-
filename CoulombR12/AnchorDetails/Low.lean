import CoulombR12.AnchorDetails.Radius

/-! At low heights the baseline lower bound follows from the actual minimum, for every pin date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Anchor
open CoulombR12.Tree (μ₀ μ₁)
open Restoration (R)
open scoped Interval
variable {B : IntervalBackground} {N s t C τ δ χ ν Q M : ℝ} {X : ℝ → Pair} {x : Pair}

open Passages (Profile)
open Passages.Angles (Calibration)
open Coordinates PinMoment
open AnchorFlight
variable {n : ℕ} {P : GroupSystem n} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right} {μ ψ A Z : ℝ}

theorem small (F : Profile P e.left e.right) (ht : t ∈ Icc 0 P.t₁) :
    R 0 P.N * Real.sqrt F.Wscale / F.Dscale =
      Passages.radius P.N F.Q / Real.sqrt F.Dscale ∧
    Passages.radius P.N F.Q / Real.sqrt F.Dscale = F.p ∧
    F.p ≤ P.r e.left e.right t := by
  have p := P.hN
  have q := F.hQ
  have w := F.p_pos
  have d := F.Dscale_pos
  refine ⟨?_,?_,F.minimum _ ht⟩
  · have j := radius F 0
    rw [Real.rpow_zero,div_one,div_one] at j
    rw [←j,div_eq_div_iff d.ne' (Real.sqrt_pos.mpr d).ne',mul_assoc,←sq,Real.sq_sqrt d.le]
  have a : 0 < Passages.radius P.N F.Q := by unfold Passages.radius; positivity
  apply (sq_eq_sq₀ (by positivity) w.le).mp
  rw [div_pow,Real.sq_sqrt d.le,Passages.radius_sq p q,Profile.Dscale]
  field_simp

lemma small_compare (F : Profile P e.left e.right) (dn : 0 ≤ δ) (nn : 1 ≤ P.N)
    (l : F.Dscale ≤ 1) :
    R 0 P.N * Real.sqrt (F.Wscale/P.N^δ) ≤
      Passages.radius P.N F.Q / Real.sqrt F.Dscale := by
  rw [←radius F δ]
  apply le_trans (b := Passages.radius P.N F.Q)
  · apply mul_le_of_le_one_right (by unfold Passages.radius; positivity [P.hN,F.hQ])
    exact Real.sqrt_le_one.mpr ((div_le_one (by positivity [P.hN])).mpr
      (l.trans (Real.one_le_rpow nn dn)))
  exact le_div_self (by unfold Passages.radius; positivity [P.hN,F.hQ])
    (by positivity [F.Dscale_pos]) (Real.sqrt_le_one.mpr l)

end
end CoulombR12.AnchorDetails
