import CoulombR12.MarkCost.Marked
import CoulombR3.Section3.SpeedPowers

/-! R12 velocity tests. Bin mass comparison on a stopped physical history without a small field assumption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (pulse_compare weight_density initial_density)
include tr
theorem bin_le (e : LocalEdge B) (j : ℕ) :
    (e.dStar A.Tbar).real (e.scaleWindow j) ≤
      A.A * Real.log B.N * LocalEdge.dyadicScale j * Marks.weight e T A.Tbar A.A := by
  have l := log_pos_of_three_le tr.setup.n₃
  have p := A.ap
  let E := e.scaleWindow j
  let q := LocalEdge.dyadicScale j
  let w := B.pulseInitialWindow e.left e.right A.Tbar
  let μ := pulseTimeMeasure B.t₁ w (B.N * B.r e.left e.right 0 ^ 2 *
    B.qScale e.left e.right 0 ^ 2)⁻¹ (B.pulseWeightDensity e.left e.right T)
  have sep (t : ℝ) (h : t ∈ Icc 0 B.t₁) : 0 < B.r e.left e.right t :=
    B.hsep _ _ e.property.2.1 e.property.2.2 t (by simpa only [tr.setup.h0] using h)
  have a := sep 0 ⟨le_rfl,tr.pos.le⟩
  have b := B.qScale_pos_of_r_pos a
  have wp : 0 < w := lt_min A.tp (div_pos a b)
  have qp : 0 < q := by unfold q LocalEdge.dyadicScale; positivity
  have h : e.dStar A.Tbar E ≤ ENNReal.ofReal q * μ E := by
    refine pulse_compare (e.scaleWindow_measurable tr.setup.h0 j) wp qp ?_ ?_
    · intro t ht
      have u := ht.1.2
      rw [max_eq_right ht.2.2,min_eq_right tr.pos.le] at u
      exact initial_density B.hN a b u
    intro t ht
    have u := ht.1.2
    rw [max_eq_left ht.2.1.le,min_eq_right ht.2.2] at u
    have a₁ := sep t ⟨ht.2.1.le,ht.2.2⟩
    exact weight_density B.hN a₁ (B.qScale_pos_of_r_pos a₁) (blockLen_pos (F.ha.trans_le F.haT) tr.setup.n₃) u
  have z : e.dStar A.Tbar E ≤ ENNReal.ofReal (A.A * Real.log B.N * q) * e.omega T A.Tbar A.A E := by
    change _ ≤ _ * (ENNReal.ofReal ((A.A * Real.log B.N)⁻¹) * μ E)
    rw [←mul_assoc,← ENNReal.ofReal_mul (by positivity),
      show A.A*Real.log B.N*q*(A.A*Real.log B.N)⁻¹=q by field_simp]
    exact h
  let := (Sync.omega_law e tr.setup.h0 (F.ha.trans_le F.haT) A.tp A.ap tr.setup.n₃).finite
  have d := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (z.trans (mul_le_mul' le_rfl (measure_mono (subset_univ E))))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at d
  exact d

lemma wt_le (e : LocalEdge B) (E : Set ℝ) :
    Wt e T A.Tbar A.A E B.t₁ ≤ Marks.weight e T A.Tbar A.A := by
  rw [Wend e _ _ _ tr.pos.le]
  let := (Sync.omega_law e tr.setup.h0 (F.ha.trans_le F.haT) A.tp A.ap tr.setup.n₃).finite
  exact measureReal_mono (subset_univ E)


end
end CoulombR12.Binned
