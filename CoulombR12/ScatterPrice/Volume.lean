import CoulombR12.ScatterPrice.Budget

/-! Arbitrary admitting sets on a fixed speed and height bin, with an optional absolute-time restriction. -/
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

def Carries (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M q h r D : ℝ) (y : Sample) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (f : Profile P e.left e.right),
    Data F S cal w A M q h r D f y

def Observed (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M c q h r D : ℝ) (y : Sample) :=
  ∃ (P : GroupSystem n) (e : LocalEdge P) (f : Profile P e.left e.right),
    Data F S cal w A M q h r D f y ∧ Weak f (c₂ F cal w.β M c) (S.s n) ∧
    ComparisonVisit.Trigger F cal w.β (center cal M) f (pin y.2.1) r D

lemma Observed.carries (l : Observed F S n cal₀ w A₁ M c q h r D y₀) :
    Carries F S n cal₀ w A₁ M q h r D y₀ := by
  obtain ⟨P,e,f,d,_⟩ := l
  exact ⟨P,e,f,d⟩

lemma bulk (np : 0 < (n:ℝ)) (qp : 0 < q) (hp : 0 < h) (lp : 0 ≤ L)
    (dates : t-s ≤ (F.base.T+A₁.Tbar)*L)
    (all : ∀ y ∈ Y, Carries F S n cal₀ w A₁ M q h r D y ∧ y.2.1 ∈ Icc s t) :
    volume Y ≤ ENNReal.ofReal (full cal₀ w.β A₁.Tbar M * (scaleP n q h)^3 * q^3 * L) := by
  have i := zero_le_one.trans (boundsR F.base w.β).1
  have b := width_pos cal₀ w.β M
  have j := PinDensity.scale_pos np qp hp
  have a := OrdinaryCost.box (Y:=Y) i (mul_pos b j).le (mul_pos b qp).le dates
    (by positivity [F.base.hT,A₁.tp]) (by
      intro y hy
      obtain ⟨⟨P,e,f,d⟩,t⟩ := all y hy
      exact d.box qp hp t)
  apply a.trans_eq
  unfold full OrdinaryCost.cost OrdinaryCost.ball
  congr 1
  ring

lemma scatter (nn : 1 ≤ (n:ℝ)) (cp : 0 < c)
    (qp : 0 < q) (hp : 0 < h) (mp : 0 ≤ M) (dp : 0 ≤ D) (xp : 0 < ξ)
    (large : ScatteredPair.Large cal₀ w.β (center cal₀ M) ξ n)
    (level : (n:ℝ)^ξ ≤ h) (narrow : r+D ≤ small cal₀ M*q)
    (money : Budget F S n cal₀ w A₁ M c η)
    (all : ∀ y ∈ Y, Observed F S n cal₀ w A₁ M c q h r D y) :
    volume Y ≤ ENNReal.ofReal (gain F cal₀ w.β M*(n:ℝ)^η*(scaleP n q h)^3*q*(r+D)^2) := by
  rcases Y.eq_empty_or_nonempty with a|⟨y,b⟩
  · rw [a,measure_empty];exact bot_le
  have np := zero_lt_one.trans_le nn
  obtain ⟨P,e,f,d,_⟩ := all y b
  have u : volume (window F S n cal₀ w A₁ M c q r D) ≤
      ENNReal.ofReal ((n:ℝ)^η*q*(enlargement F cal₀ w.β (center cal₀ M)*(r+D))^2) :=
    money q _ qp (d.speeds.1.trans f.hQ1) (d.tol nn dp)
  have z := ScatteringPin.volume_both (Y:=Y) np (R:=center cal₀ M*scaleP n q h)
    (F:=F) (U:=window F S n cal₀ w A₁ M c q r D) (by
      intro y hy
      obtain ⟨P',e',f',d',weak,test⟩ := all y hy
      exact d'.captured cp qp hp mp dp xp large level narrow weak test)
  have g := zero_lt_one.trans_le (center_one cal₀ M)
  have i := PinDensity.scale_pos np qp hp
  refine (z.trans (mul_le_mul_right (mul_le_mul_right u _) _)).trans_eq ?_
  rw [IntervalBackground.volume_closedBall_R3 _ (by positivity),
    show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,
    ←ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg]),←ENNReal.ofReal_mul (by norm_num)]
  unfold gain
  congr 1
  ring

end
end CoulombR12.ScatterPrice
