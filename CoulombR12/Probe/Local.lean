import CoulombR12.Probe.Common
import CoulombR12.Jump.Cases
import CoulombR12.Returns.Chain

/-! The local hitting bound for one ordinary velocity, with the launch speed restriction retained. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Probe
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {α : Type*} {Z : ℝ → R3} {K K' : Set PhasePoint}
    {n : ℕ} {L B p₀ p₁ p₂ ρ ε : ℝ} {E : Set Launch} {l : Launch}

def shortTime (P : Density T) (a : ℝ) :=
  {t ∈ Icc 0 T | |t-a| ≤ Local.localTime P.M}

def young (P : Density T) (Z : ℝ → R3) (a D δ p : ℝ) (z : PhasePoint) :=
  ‖z.2‖ ≤ D ∧ ∃ t ∈ shortTime P a, δ ≤ |t-a| ∧ dist (P.move a t z).1 (Z t) ≤ p

def price (P : Density T) (D : ℝ) :=
  8 * (257 * unitBallVolumeR3) * ((2 + 2 * (D + P.M*T)) / (14/15)) ^ 2

theorem cap (R : ℝ) (v : R3) (r : ℝ) (hr : 0 ≤ r) :
    roughPinVelocityLaw R (closedBall v r) ≤ ENNReal.ofReal (257 * unitBallVolumeR3 * r^2) := by
  rcases hr.eq_or_lt with hR | hR
  · subst r
    rw [Metric.closedBall_zero, roughPinVelocityLaw]
    have h := (withDensity_absolutelyContinuous (volume.restrict (Metric.closedBall (0 : R3) R))
      (fun u => ENNReal.ofReal ‖u‖⁻¹)).trans Measure.absolutelyContinuous_restrict
    rw [h (measure_singleton v)]
    exact bot_le
  exact roughPinVelocityLaw_ball R v hR

theorem local_cost (P : Density T) (ha : a ∈ Icc 0 T) (dn : 0 ≤ D)
    (l : Branch.Speed Z T D) (pp : 0 < p) (b : p ≤ δ) (R : ℝ) (z : PhasePoint) :
    roughPinVelocityLaw R {u | young P Z a D δ p (z+(0,u))} ≤
      ENNReal.ofReal (price P D * (p/δ)) := by
  let V := fun u t => (P.move a t (z+(0,u))).1
  let I := shortTime P a
  let S := {u : R3 | ‖z.2+u‖ ≤ D}
  have h := mul_nonneg P.m_nonneg (ha.1.trans ha.2)
  have g := unitBallVolumeR3_nonneg
  simp only [young,dist_eq_norm]
  refine later_encounter_measure_restricted_le (S:=S) (X:=V) (I:=I)
    (c_exp:=14/15) (V:=D+P.M*T) (by positivity) (cap R) pp b
    (by norm_num) (add_nonneg dn h) ?_ ?_ ?_
  · intro u v t ht
    have y (u : R3) : z + ((0,u):PhasePoint) = (z.1,z.2+u) := Prod.ext (add_zero _) rfl
    simp only [V,y,P.move_eq ha ht.1]
    have b := Local.flow_expansion (Window.canonical P) (g:=fun _ => 0) integrableOn_zero
      ha ht.1 ht.2 z.1 (z.2+u) (z.2+v)
    rw [add_sub_add_left_eq_sub] at b
    exact b
  · intro u hu t ht s hs
    exact (dist_eq_norm _ _).symm.trans_le (P.pos_dist ha hs.1 ht.1 (z:=z+(0,u)) hu)
  intro t ht s hs
  exact (l t ht.1 s hs.1).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right h)
    (abs_nonneg _))


end
end CoulombR12.Probe
