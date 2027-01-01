import CoulombR12.ElasticReading.Volume

/-! A freely chosen loss smaller than both varpi and the requested final loss. -/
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

def varpi (ψ : ℝ) := ψ/1000

def alpha (ψ δ : ℝ) := varpi ψ/2-4*δ
def tolerance (N ψ δ : ℝ) := N^(-varpi ψ/2+2*δ)
def exponent (ψ δ : ℝ) := (1-varpi ψ)/2+δ

def external (B : VlasovBackground) (β N ψ τ : ℝ) :=
  Marks.constant B β * Marks.raw N (ψ/8+τ)

structure Fine (ψ τ δ η : ℝ) : Prop where
  pos : 0 < ψ
  small : ψ ≤ 1
  tiny : τ ≤ 1/8
  dp : 0 < δ
  loss : 100*δ ≤ varpi ψ
  charge : 10*δ ≤ η

theorem choose (p : 0 < ψ) (u : ψ ≤ 1) (l : τ ≤ 1/8) (ep : 0 < η) :
    ∃ δ, Fine ψ τ δ η := by
  have h : 0 < varpi ψ := by unfold varpi;positivity
  refine ⟨min (varpi ψ/100) (η/10),p,u,l,by positivity,?_,?_⟩
  · linarith only [min_le_left (varpi ψ/100) (η/10)]
  linarith only [min_le_right (varpi ψ/100) (η/10)]

variable (d₀ : Fine ψ τ δ η)
include d₀

lemma Fine.bound : varpi ψ ≤ 1/1000 := by unfold varpi;linarith [d₀.small]

lemma Fine.fee : δ ≤ 1/100000 := by linarith [d₀.loss,d₀.bound]

lemma Fine.ap : 0 < alpha ψ δ := by unfold alpha;linarith [d₀.loss,d₀.dp]

lemma Fine.ep : 0 ≤ exponent ψ δ := by unfold exponent;linarith [d₀.bound,d₀.dp]

lemma Fine.high (nn : 1 ≤ N) : N^(1/2:ℝ) ≤ N^(1-5*δ) :=
  Real.rpow_le_rpow_of_exponent_le nn (by linarith [d₀.fee])

lemma Fine.strip (nn : 1 ≤ N) (qp : N^(-δ) ≤ Q) :
    halfCore N Q ≤ N^(-(1/8:ℝ)) := by
  have np := zero_lt_one.trans_le nn
  have g : N^(1-3*δ) ≤ effective N Q := by
    calc
      _ = N*(N^(-δ))^3 := by
        rw [←Real.rpow_mul_natCast np.le,show 1-3*δ = 1+ -δ*(↑(3:ℕ):ℝ) by push_cast;ring,
          Real.rpow_add np,Real.rpow_one]
      _ ≤ _ := by unfold effective;gcongr
  have e : 0 < effective N Q := (Real.rpow_pos_of_pos np _).trans_le g
  unfold halfCore
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos np _) g
    (by norm_num : -(1/4:ℝ) ≤ 0)).trans ?_
  rw [←Real.rpow_mul np.le]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith [d₀.fee])

end
end CoulombR12.LargeDeflection
