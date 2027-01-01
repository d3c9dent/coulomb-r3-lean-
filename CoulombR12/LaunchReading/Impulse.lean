import CoulombR12.ScatteredPair.Comparison

/-! Undo the smooth motion up to the actual pin, keeping the full impulse in its intrinsic units. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchReading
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

def pulse (f : Profile P e.left e.right) :=
  pulseTheta P.N f.p f.Q * f.Q

lemma pulse_pos (f : Profile P e.left e.right) : 0 < pulse f := by
  unfold pulse pulseTheta
  positivity [P.hN,f.p_pos,f.hQ]

lemma paid (m : Match cal f) :
    impulse P.N P.t₁ (Repeat.radius e) ≤ cal.K2 * pulse f := by
  rw [pulse,←m.mass,←mul_assoc]
  exact f.law.total.2

lemma total (d : Input cal f β C₇ s H G) (r : SignedFlight.Side e i j)
    (hu : u ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁) :
    ‖∫ w in u..t, SignedFlight.charge B P i w‖ ≤ 2*G + cal.K2*pulse f := by
  have l := SignedFlight.apply_mass d.actual r d.signal_le hu ht
  exact l.trans (add_le_add le_rfl ((setIntegral_mono_set (f.law.integrable 2)
    (Eventually.of_forall fun r => by positivity [P.hN])
    (uIcc_subset_Icc hu ht).eventuallySubset).trans (paid d.toMatch)))

lemma undo (d : Input cal₀ f β C₇ s H G) (r : SignedFlight.Side e i j) :
    dist (history P 0 i) (lift F s (history P s i)) ≤
      SignedFlight.error F.base.L0 * (2*G + cal₀.K2*pulse f) := by
  have h : (0:ℝ) ∈ Icc 0 P.t₁ := ⟨le_rfl,d.actual.ph.nn⟩
  have p := pulse_pos f
  have w : 0 ≤ 2*G + cal₀.K2*pulse f := by positivity [d.gp,cal₀.pos2]
  have m (u) (hu : u ∈ uIcc s 0) := total d r (uIcc_subset_Icc d.date h hu) d.date
  rw [dist_eq_norm]
  refine SignedFlight.transfer d.actual d.date h left_mem_uIcc one_pos w ?_
    (fun u hu _ => m u hu) (m 0 right_mem_uIcc) ?_
  · simpa only [div_one] using m
  simpa [history] using w

end
end CoulombR12.LaunchReading
