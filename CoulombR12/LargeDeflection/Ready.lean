import CoulombR12.LargeDeflection.Budget

/-! One lower cutoff on N, fixed before choosing the bins, samples or histories. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LargeDeflection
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
variable {v₀ Z J U : ℝ}
open ScatterPrice (switched coefficient)
open PlainJump (Frame)
open Passages.Marks (low weight noMark marked)

open ScatterPrice (full full_nn coefficient_pos small_pos Carries)
open ElasticReading (volumeRate rate_nn After allow)

def earlyRate (cal : Calibration B) (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ) :=
  coefficient cal w.β A * full cal w.β A.Tbar M

def lateRate (cal : Calibration B) (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ) :=
  coefficient cal w.β A * volumeRate cal M

lemma early_nn (cal : Calibration B) (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ) :
    0 ≤ earlyRate cal w A M :=
  mul_nonneg (coefficient_pos ..).le (full_nn cal w.β M A.tp.le)

lemma late_nn (cal : Calibration B) (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ) :
    0 ≤ lateRate cal w A M :=
  mul_nonneg (coefficient_pos ..).le (rate_nn ..)

structure Ready (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (M c δ : ℝ) (n : ℕ) : Prop where
  large : ScatteredPair.Large cal w.β (center cal M) (1/2) n
  size : infR F.base w.β / n ≤ 1
  two : 2 ≤ (n:ℝ)^δ
  md : M ≤ (n:ℝ)^δ
  theta : cal.theta^2 ≤ (n:ℝ)^δ
  threshold : (n:ℝ)^(-δ) ≤ c*(S.s n)^4
  external : Marks.constant F.base w.β ≤ (n:ℝ)^δ
  small : (ScatterPrice.small cal M)⁻¹ ≤ (n:ℝ)^δ
  price : ScatteredPair.price F cal w.β (center cal M) ≤ (n:ℝ)^δ
  span : 2/(F.base.T+A.Tbar) ≤ (n:ℝ)^δ
  logs : PairStage.Log cal A n δ
  fee : (earlyRate cal w A M + lateRate cal w A M) * Real.log n ≤ (n:ℝ)^δ
  buffer : Buffer F S ((n:ℝ)^(-alpha A.ψ δ)) n
  vol : volume (allow F S n cal w.β ((n:ℝ)^(-alpha A.ψ δ))) ≤
    ENNReal.ofReal (ratio n A.ψ δ)

theorem ready (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (M : ℝ)
    (hyp : Returns.Admissible W₀ F.toDensity) (cp : 0 < c) (g : Fine A.ψ τ δ η) :
    ∀ᶠ n : ℕ in atTop, Ready F S cal w A M c δ n := by
  have t := tendsto_natCast_atTop_atTop (R:=ℝ)
  have l := (tendsto_rpow_atTop g.dp).comp t
  have k := PinMoment.log_budget g.dp
    (add_nonneg (early_nn cal w A M) (late_nn cal w A M)) 1
  filter_upwards [t.eventually (ScatteredPair.large cal w.β (center cal M)
      (show (0:ℝ) < 1/2 by norm_num)),t.eventually_ge_atTop (infR F.base w.β),
    l.eventually_ge_atTop 2,l.eventually_ge_atTop M,l.eventually_ge_atTop (cal.theta^2),
    beat S cp g.dp,l.eventually_ge_atTop (Marks.constant F.base w.β),
    l.eventually_ge_atTop (small cal M)⁻¹,
    l.eventually_ge_atTop (ScatteredPair.price F cal w.β (center cal M)),
    l.eventually_ge_atTop (2/(F.base.T+A.Tbar)),PairStage.logs cal A g.dp,t.eventually k,
    ElasticEnergy.buffer F S g.ap,ElasticReading.volume_allow S cal w.β hyp g.ap]
    with n big m two md th floor ext sml cost span logs fee buf vol
  exact ⟨big,(div_le_one (by linarith [big.funds.size] : 0 < (n:ℝ))).mpr m,two,md,th,
    floor,ext,sml,cost,span,logs,by simpa only [pow_one,Real.rpow_zero,mul_one] using fee,buf,vol⟩

end
end CoulombR12.LargeDeflection
