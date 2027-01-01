import CoulombR12.PairIntegral.Edge

/-! A single free endpoint costs a constant independent of all bin scales. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}

variable (F : FlowData a T) (i j : Bin n C)

def unit (C : ℝ) := unitBallVolumeR3^2 * C^6

lemma unit_nn (C : ℝ) : 0 ≤ unit C := by unfold unit;positivity

lemma atom_mass (cn : 0 ≤ C) :
    (∫⁻ y, atom C i.p i.q y) = ENNReal.ofReal (unit C*i.q^2) := by
  have p := i.pp
  have q := i.qp
  simp only [atom]
  rw [lintegral_indicator Lag.box_m,setLIntegral_const,Lag.box_eq (by positivity)
    (by positivity),←ENNReal.ofReal_mul (by positivity),Lag.content,unit]
  congr 1
  field_simp

lemma fixed (h : s ∈ Icc (-a) T) (cn : 0 ≤ C) (z : PhasePoint) :
    (∫⁻ y, edge F i y z s) ≤ ENNReal.ofReal (unit C) := by
  have : (volume : Measure PhasePoint).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod];exact Measure.prod.instIsAddHaarMeasure _ _
  have g : MeasurePreserving (coast F s) volume volume := CycleLocal.orbit_vol _ _ h.2
  have m : Measurable fun v => atom C i.p i.q (v-coast F s z) :=
    (atom_m ..).comp (measurable_id.sub measurable_const)
  refine le_trans (le_of_eq (g.lintegral_comp m)) ?_
  rw [lintegral_sub_right_eq_self (atom C i.p i.q),atom_mass i cn]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_of_le_one_right (unit_nn C) (pow_le_one₀ i.qp.le i.top))

def mass (_F : FlowData a T) (C : ℝ) := unit C * (T- -a)

lemma mass_nn (F : FlowData a T) (C : ℝ) : 0 ≤ mass F C :=
  mul_nonneg (unit_nn C) (sub_nonneg.mpr (FreeDwell.ab F))

lemma W_right (cn : 0 ≤ C) (z : PhasePoint) :
    (∫⁻ y, W F C i.p i.q y z) ≤ ENNReal.ofReal (mass F C) := by
  have m : Measurable (uncurry fun y t => edge F i y z t) :=
    edge_m F i measurable_fst measurable_const measurable_snd
  change (∫⁻ y, ∫⁻ t in Icc (-a) T, edge F i y z t) ≤ _
  rw [lintegral_lintegral_swap (f:=fun y t => edge F i y z t) m.aemeasurable,mass,
    ENNReal.ofReal_mul (unit_nn C),←Real.volume_Icc,←setLIntegral_const]
  exact setLIntegral_mono measurable_const (fun t h => fixed F i h cn z)

lemma W_left (cn : 0 ≤ C) (x : PhasePoint) :
    (∫⁻ y, W F C i.p i.q x y) ≤ ENNReal.ofReal (mass F C) := by
  simp_rw [FreeDwell.reflects F C i.p i.q x]
  exact W_right F i cn x

end
end CoulombR12.PairIntegral
