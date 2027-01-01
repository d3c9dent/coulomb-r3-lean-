import CoulombR12.ScatterPrice.Theorem
import CoulombR12.ElasticEnergy.Launch
import CoulombR12.PairStage.Height

/-! Exact elastic launch with the same absolute time, and no adjustment of asymptotic speeds. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ElasticReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}

def chart (F : FlowData a T) (p : DatedPin.Pin) : Seed :=
  let v := DatedPin.recordPin F.toDensity p
  (v.1,v.2.2,v.2.1)

lemma chart_vol (F : FlowData a T) : MeasurePreserving (chart F) volume volume :=
  ((MeasurePreserving.id (volume : Measure (ℝ × R3))).prod
    (Measure.measurePreserving_swap (μ:=volume) (ν:=volume))).comp
    (DatedPin.preserves F.toDensity)

lemma chart_ticket (F : FlowData a T) (e : LocalEdge P) (k : Bool) (hs : s ∈ Icc 0 T) :
    chart F (LaunchReading.ticket F e s k) = seed e s (Wside e s k) := by
  unfold chart DatedPin.recordPin LaunchReading.ticket
  simp only [max_eq_left hs.1,lift]
  rw [F.toDensity.inverse_move hs F.origin]
  have m := SignedFlight.split_vel e s (Wside e s k)
  have a := congrArg Prod.snd m
  dsimp only [Prod.snd_add] at a
  unfold seed ScatteredPair.left
  rw [← a]
  rfl

lemma lengths (d : Input cal f β C₇ s H G) (k : Bool) :
    ‖Wside e s false‖ = ‖Wside e s k‖ := by
  have a := ScatteredPair.scale d
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Scattering.velocity_sq a.size a.pin _).trans (Scattering.velocity_sq a.size a.pin _).symm)

lemma seed_bound (d : Input cal f β C₇ s H G)
    (ran : TreeVolume.Ranges P B A β e.left e.right s) (k : Bool) :
    inside (bound B β cal) (seed e s (Wside e s k)) := by
  have i := ScatteredPair.scale d
  exact ElasticEnergy.size cal ran ((i.velocity_norm k).2.trans
    (mul_le_of_le_one_right i.high.le f.hQ1))

end
end CoulombR12.ElasticReading
