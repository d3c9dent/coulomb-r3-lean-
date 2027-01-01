import CoulombR12.TreeReturns.Target
import CoulombR12.Dates.Intense

/-! Lower peak from the measured weight, uniformly in every exponent bin and at the physical system's own value of N. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}

variable {B : VlasovBackground} {cal : Calibration B} {S : Graph.Settings}

theorem peak_mass (hn : 3 ≤ P.N) (app : cal.Applies e) (S : Graph.Settings) :
    e.initialScale * Dates.mass B S e ≤ Dates.cost cal S * Real.log P.N * primary e := by
  have keep := app
  obtain ⟨F,q,_⟩ := keep
  have id : primary e = e.initialScale*F.Wscale := by
    have y : F.Dscale = primary e := by rw [F.peak_eq,q]; rfl
    rw [←y,F.Dscale_eq,q]
  have up : Dates.mass B S e ≤ Dates.cost cal S * Real.log P.N * F.Wscale := by
    rw [Profile.Wscale,q]
    exact Dates.mass_upper S hn app
  rw [id,mul_left_comm (Dates.cost cal S * Real.log P.N)]
  exact mul_le_mul_of_nonneg_left up (q ▸ F.hQ.le)

theorem strong (hn : 3 ≤ P.N) (app : cal.Applies e)
    (l : P.N^x ≤ 2*Dates.mass B S e) (sp : P.N^(-ξ) ≤ e.initialScale)
    (price : 2 * Dates.cost cal S * Real.log P.N ≤ P.N^δ)
    (goal : v+δ ≤ x-ξ) : P.N^v ≤ primary e := by
  have nn : 1 ≤ P.N := by linarith
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le sp
  have keep := app
  obtain ⟨F,q,_⟩ := keep
  have hp : 0 ≤ primary e := by
    rw [show primary e = F.Dscale by rw [F.peak_eq,q];rfl]
    exact F.Dscale_pos.le
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos np δ)
  rw [←Real.rpow_add np]
  refine (Real.rpow_le_rpow_of_exponent_le nn goal).trans ?_
  rw [sub_eq_add_neg,Real.rpow_add np,mul_comm]
  refine (mul_le_mul sp l (by positivity) qp.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (peak_mass hn app S) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [←mul_assoc,←mul_assoc,mul_comm (primary e)]
  exact mul_le_mul_of_nonneg_right price hp

theorem tall (cal : Calibration B) (S : Graph.Settings) (dp : 0 < δ) :
    ∀ᶠ N : ℝ in atTop, ∀ {n : ℕ} {P : GroupSystem n} {e : LocalEdge P} {x ξ v : ℝ},
      P.N = N → cal.Applies e → N^x ≤ 2*Dates.mass B S e → N^(-ξ) ≤ e.initialScale →
      v+δ ≤ x-ξ → N^v ≤ primary e := by
  have p : 0 < Dates.cost cal S := by
    unfold Dates.cost Calibration.qf
    positivity [B.hT,cal.pos2,cal.pos3,cal.hp,zero_lt_one.trans_le cal.cq,cal.cp,S.ap]
  filter_upwards [eventually_ge_atTop (3:ℝ),Route.absorb (2*Dates.cost cal S) 1
    (by positivity) dp] with N hn c n P e x ξ v np ap h sp g
  subst N
  exact strong hn ap h sp (by simpa using c) g

end
end CoulombR12.TreeReturns
