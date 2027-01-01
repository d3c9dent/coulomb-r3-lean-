import CoulombR12.RepeatHit.Admit

/-! Projecting a signed pin onto launch time and velocity, with explicit costs for both early strips. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RepeatMeasure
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
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}
open CommonPath (Tracks Fits step factor limit)
open Comparison (error)
open TreeVolume (here)
variable {X₁ X₂ : ℝ → PhasePoint} {b₀ : RoughPin} {o : Fin n}
    {c : ℝ} {γ : H.verts} {R : ℝ}
open RepeatHit (Shot Tested hit Size)
open Probe
variable {m₀ : Measure R3} [IsProbabilityMeasure m₀] {E : Set Launch}
    {ν : Measure RoughPin} {K₀ : ℝ≥0∞} {S₁ : Set RoughPin}
    {r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n} {N : ℝ}

theorem project (rp : 0 < R) (a T : ℝ) (m₀ : Measure R3) [IsProbabilityMeasure m₀]
    (E : Set Launch) :
    FreePin.ref a T R m₀ (Fork.launch ⁻¹' E ∩ Route.phys T) ≤ Fork.law T R E := by
  have := Fork.law_finite T rp
  let H := toMeasurable (Fork.law T R) E
  have b : MeasurableSet H := measurableSet_toMeasurable _ _
  have p : Measurable Fork.launch := by unfold Fork.launch;fun_prop
  refine (measure_mono (show Fork.launch ⁻¹' E ∩ Route.phys T ⊆ Fork.launch ⁻¹' H ∩ Route.phys T from
    fun _ y => ⟨subset_toMeasurable _ _ y.1,y.2⟩)).trans ?_
  rw [←Measure.restrict_apply (p b)]
  refine (Route.signed_one a T rp m₀ _).trans ?_
  rw [←(Fork.insert_one T rp m₀).measure_preimage (p b).nullMeasurableSet]
  rw [show (fun z : R3 × Launch => Fork.pin z.1 z.2) ⁻¹' (Fork.launch ⁻¹' H) =
    univ ×ˢ H from by ext z;exact (and_iff_right trivial).symm]
  rw [Measure.prod_prod,measure_univ,one_mul,measure_toMeasurable]

def strip (N : ℝ) :=
  Route.low (VelocityTest.lag N) ∪ {q : RoughPin | q.1 ∈ Icc 0 (VelocityTest.lag N)}

def fee (a T R N : ℝ) :=
  ENNReal.ofReal (Route.toll a T R*VelocityTest.lag N) +
    ENNReal.ofReal (VelocityTest.lag N) * ENNReal.ofReal (Route.size R)

theorem strip_price (j : -a ≤ T) (rp : 0 < R) (nn : 1 ≤ N)
    (m : Measure R3) [IsProbabilityMeasure m] :
    FreePin.ref a T R m (strip N) ≤ fee a T R N := by
  have := Fork.velocity_finite rp
  have e : FreePin.ref a T R m ≤ (1:ℝ≥0∞) • (volume.prod (m.prod (roughPinVelocityLaw R))) := by
    rw [one_smul]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have b := roughPin_time_window (a:=0) (b:=VelocityTest.lag N) rp e
  rw [one_mul,sub_zero] at b
  exact (measure_union_le ..).trans (add_le_add (Route.early_cost j rp
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le nn) _)
    (Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num)) m) b)

end
end CoulombR12.RepeatMeasure
