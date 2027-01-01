import CoulombR12.RepeatMeasure.Signed

/-! Each pin either lies in the discarded strips or pays the two-part hitting estimate. -/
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

def pay (P : Density T) (a R D N : ℝ) :=
  fee a T R N + Gate.amount P D (VelocityTest.lag N) (hit N) (Route.gain N) (N^Jump.testExp)

def tagged (r₁ : Comparison.Check F S c₀ d₁ D₁ 0 n) (m₁ : ℕ)
    (X₁ X₂ : ℝ → PhasePoint) (D : ℝ) : Set RoughPin :=
  strip n ∪ (Fork.launch ⁻¹' (r₁.gate m₁).admitted X₁ 0 (fun t => (X₂ t).1)
    D (VelocityTest.lag n) (hit n) ∩ Route.phys T)

theorem cost (m₁ : ℕ) (scale : Size F w l n) (atime : -a ≤ T) (rp : 0 < R)
    (xp : Continuous X₁) (yp : Continuous X₂)
    (speed : Branch.Speed (fun t => (X₂ t).1) T D) (dn : 0 ≤ D)
    (m : Measure R3) [IsProbabilityMeasure m] :
    FreePin.ref a T R m (tagged r₁ m₁ X₁ X₂ D) ≤ pay F.toDensity a R D n := by
  have h := zero_lt_one.trans_le scale.one
  have z := (r₁.gate m₁).total xp 0 yp.fst speed dn (Real.rpow_pos_of_pos h _)
    (RepeatHit.lag_hit scale.one) rp (Route.gain_pos h) scale.buffer
  exact (measure_union_le ..).trans (add_le_add (strip_price atime rp scale.one m)
    ((project rp _ _ m _).trans z))

theorem capture (cp : 0 ≤ C) (scale : Size F w l n)
    (h₁ : Tracks U o (step F w l) X₁) (h₂ : Tracks U i (factor F w 1) X₂)
    (mB : B ∈ U) (t : Tested F S w A C r₁ m₁ B i j o) (permit : Route.Permit (VelocityTest.lag n) b₀)
    (late : VelocityTest.lag n ≤ b₀.1 → Shot B i j o b₀) :
    b₀ ∈ tagged r₁ m₁ X₁ X₂ (limit F w C) := by
  by_cases h : b₀.1 < 0
  · exact .inl (.inl (Route.early permit h (Real.rpow_pos_of_pos (zero_lt_one.trans_le scale.one) _)))
  rcases le_total b₀.1 (VelocityTest.lag n) with a|a
  · exact .inl (.inr ⟨le_of_not_gt h,a⟩)
  have u := late a
  exact .inr ⟨RepeatHit.admits h₁ h₂ mB scale cp t u,⟨u.1.1,u.1.2.trans t.span.2⟩,trivial⟩

end
end CoulombR12.RepeatMeasure
