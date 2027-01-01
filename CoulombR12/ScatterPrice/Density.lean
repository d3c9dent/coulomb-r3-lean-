import CoulombR12.ScatterPrice.Cases

/-! The actual ordinary physical law times the graph inverse, before absorbing logarithmic losses. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatterPrice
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

/-- Root Lebesgue phase times the ordinary pin law, including its true
negative-time contribution. -/
def law (B : VlasovBackground) (w : Coordinates.Range) (A : Graph.Settings) (n : ℕ) :
    Measure Sample :=
  volume.prod (volume.withDensity (Volume.basicPin w B A n))

def coefficient (cal : Calibration B) (β : ℝ) (A : Graph.Settings) :=
  8*cal.Cq*PinDensity.growth A.Tbar B.T (infR B β) (spanR B β) / A.A

lemma coefficient_pos (cal : Calibration B) (β : ℝ) (A : Graph.Settings) :
    0 < coefficient cal β A := by
  have i := zero_lt_one.trans_le cal.cq
  have j := PinDensity.growth_pos A.tp B.hT (boundsR B β).1 (infR B β)
  unfold coefficient
  positivity [A.ap]

/-- The graph inverse is Q/height. A constant or logarithmic multiplicity
can be applied outside this quantity. -/
def switched (B : VlasovBackground) (w : Coordinates.Range) (A : Graph.Settings)
    (n : ℕ) (q h : ℝ) (Y : Set Sample) :=
  ENNReal.ofReal (q/h) * law B w A n Y

theorem dominate (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y) :
    law F.base w A₁ n Y ≤ ENNReal.ofReal
      (coefficient cal₀ w.β A₁ * Real.log n / (scaleP n q h ^ 3*q)) * volume Y := by
  have np : 0 < (n:ℝ) := by linarith
  have bp := PinDensity.scale_pos np qp hp
  have lp := log_pos_of_three_le nn
  have a := A₁.ap
  have m : Measurable (Volume.basicPin w F.base A₁ n) := TreeVolume.free_meas ..
  rw [law,prod_withDensity_right m,←Measure.volume_eq_prod]
  apply PinDensity.dominated (m.comp measurable_snd)
  intro y hy
  obtain ⟨P,e,f,d⟩ := all y hy
  have b := d.min_shift qp hp
  have g := PinDensity.point (A:=A₁.A) nn (boundsR F.base w.β).2 (boundsR F.base w.β).1
    F.base.hT A₁.tp size bp qp (zero_lt_one.trans_le cal₀.cq) b.1 b.2.2
  apply g.trans_eq
  rw [TreeVolume.factor,←ENNReal.ofReal_mul (by positivity),coefficient]
  congr 1
  field_simp

theorem product (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y)
    (vol : volume Y ≤ ENNReal.ofReal (R*(scaleP n q h)^3*q)) :
    switched F.base w A₁ n q h Y ≤
      ENNReal.ofReal (coefficient cal₀ w.β A₁ * Real.log n * (q/h) * R) := by
  have np : 0 < (n:ℝ) := by linarith
  have p := PinDensity.scale_pos np qp hp
  have a := coefficient_pos cal₀ w.β A₁
  have l := log_pos_of_three_le nn
  have z := dominate nn size qp hp all
  refine (mul_le_mul_right (z.trans (mul_le_mul_right vol _)) (ENNReal.ofReal (q/h))).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end
end CoulombR12.ScatterPrice
