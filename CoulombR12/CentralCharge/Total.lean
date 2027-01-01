import CoulombR12.ScatterPrice.Price

/-! The whole signed time interval costs Q cubed over the peak, with the effective particle number explicit. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.CentralCharge
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 ScatterPrice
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

theorem pair (np : 0 < N) (q h : ℝ) : q^3/h = N⁻¹*effective N q/h := by
  rw [effective,← mul_assoc,inv_mul_cancel₀ np.ne',one_mul]

theorem integrated (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y) :
    switched F.base w A₁ n q h Y ≤
      ENNReal.ofReal (coefficient cal₀ w.β A₁ * full cal₀ w.β A₁.Tbar M *
        Real.log n * ((n:ℝ)⁻¹*effective n q/h)) := by
  have z : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y ∧ y.2.1 ∈ Icc (-A₁.Tbar) T := by
    intro y hy
    refine ⟨all y hy,?_⟩
    obtain ⟨_,_,_,d⟩ := all y hy
    exact d.time
  have m : T- -A₁.Tbar ≤ (F.base.T+A₁.Tbar)*1 := by rw [sub_neg_eq_add,mul_one]; exact le_rfl
  have f := strip nn size qp hp zero_le_one m z
  rwa [mul_one,pair (show 0 < (n:ℝ) by linarith)] at f

end
end CoulombR12.CentralCharge
