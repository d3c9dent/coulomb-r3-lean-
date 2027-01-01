import CoulombR12.Primitive.Free

/-! Signed measurements cost at most four times the measurement error even when read before time zero. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable (Y : RoughLeg (Icc (-a) T) F.base.E g)
  (acc : Accurate l F r₁ u₀ B) (sig : Signal l B a T C u₀ i g)
open PinMoment Restoration
variable {g' : ℝ → R3} (Y' : RoughLeg (Icc (-a) T) F.base.E g')

include sig in
lemma along (v : Signal l B a T C u₀ j g')
    (hs : s ∈ Icc (-a) T) (d : ‖(path Y' s-path Y s) - segment B j i s‖ ≤ D) :
    delta (F:=F) B j Y' (pin s) ≤ delta (F:=F) B i Y (pin s) + 4*D := by
  have h : -1 ≤ s := (neg_le_neg (F.haT.trans F.hT)).trans hs.1
  rw [free_leg Y sig hs,free_leg Y' v hs,←Kick.cast_sub,Restoration.segment] at d
  have e := (Kick.shear_gap s _ _ h).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  rw [Prod.norm_def] at e
  let t := pin s
  have x : ‖(B.x j t - Y'.x t) - (B.x i t - Y.x t)‖ ≤ 2*D := by
    rw [show (B.x j t-Y'.x t)-(B.x i t-Y.x t) =
      (B.x j t-B.x i t)-(Y'.x t-Y.x t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).1
  have y : ‖(B.v j t - Y'.v t) - (B.v i t - Y.v t)‖ ≤ 2*D := by
    rw [show (B.v j t-Y'.v t)-(B.v i t-Y.v t) =
      (B.v j t-B.v i t)-(Y'.v t-Y.v t) by abel,norm_sub_rev]
    exact (max_le_iff.mp e).2
  change delta (F:=F) B j Y' t ≤ delta (F:=F) B i Y t + 4*D
  unfold delta
  linarith only [x,y,norm_le_norm_sub_add (B.x j t-Y'.x t) (B.x i t-Y.x t),
    norm_le_norm_sub_add (B.v j t-Y'.v t) (B.v i t-Y.v t)]

end
end CoulombR12.Primitive
