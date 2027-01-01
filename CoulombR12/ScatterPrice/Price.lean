import CoulombR12.ScatterPrice.Density

/-! Integrated central cost on the full time range and on arbitrary absolute-time strips. -/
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

theorem strip (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (qp : 0 < q) (hp : 0 < h) (lp : 0 ≤ L)
    (dates : t-s ≤ (F.base.T+A₁.Tbar)*L)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y ∧ y.2.1 ∈ Icc s t) :
    switched F.base w A₁ n q h Y ≤
      ENNReal.ofReal (coefficient cal₀ w.β A₁ * full cal₀ w.β A₁.Tbar M *
        Real.log n * (q^3/h) * L) := by
  have v := bulk (by linarith : 0 < (n:ℝ)) qp hp lp dates all
  have u := product (R:=full cal₀ w.β A₁.Tbar M*q^2*L) nn size qp hp
    (fun y hy => (all y hy).1) (v.trans_eq (by congr 1;ring))
  exact u.trans_eq (by congr 1;ring)

theorem price (nn : 3 ≤ (n:ℝ)) (size : infR F.base w.β / n ≤ 1)
    (ep : 0 ≤ η) (cp : 0 < c)
    (qp : 0 < q) (hp : 0 < h) (mp : 0 ≤ M) (dp : 0 ≤ D) (xp : 0 < ξ)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) ξ n)
    (level : (n:ℝ)^ξ ≤ h) (money : Budget F S n cal₀ w A₁ M c η)
    (all : ∀ y ∈ Y, Observed F S n cal₀ w A₁ M c q h r D y) :
    switched F.base w A₁ n q h Y ≤
      ENNReal.ofReal ((coefficient cal₀ w.β A₁ * limit F cal₀ w.β A₁.Tbar M *
        Real.log n * (n:ℝ)^η)*(q/h)*(r+D)^2) := by
  have v := volume_price ep (by linarith) cp qp hp mp dp xp large level money all
  have u := product (R:=limit F cal₀ w.β A₁.Tbar M*(n:ℝ)^η*(r+D)^2) nn size qp hp
    (fun y hy => (all y hy).carries) (v.trans_eq (by congr 1;ring))
  exact u.trans_eq (by congr 1;ring)

lemma formula (np : 0 < N) (qp : 0 < q) (η r D h : ℝ) :
    N^η * (q/h) * (r+D)^2 =
      N^(-1+η) * (effective N q/h) * ((r+D)/q)^2 := by
  rw [Real.rpow_add np,Real.rpow_neg_one,effective]
  field_simp

end
end CoulombR12.ScatterPrice
