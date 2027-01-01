import CoulombR12.LargeDeflection.Dominant

/-! Sizes of the return tube and the early strip, and separation of the first two tests. -/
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

lemma width (nn : 1 ≤ N) (speed : N^(-δ) ≤ Q) (cost : -1+2*ν+δ ≤ 2*γ) :
    Marks.wide N ν Q ≤ N^γ := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  apply (sq_le_sq₀ (Marks.wide_pos np qp).le (by positivity)).mp
  rw [Initial.wide_sq np qp,←Real.rpow_mul_natCast np.le]
  refine (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos np _) speed).trans ?_
  rw [←Real.rpow_sub np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by push_cast;linarith)

variable (g : Fine ψ τ δ η)
include g

lemma Fine.width (nn : 1 ≤ N) (speed : N^(-δ) ≤ Q) :
    Marks.wide N (exponent ψ δ) Q ≤ tolerance N ψ δ := by
  apply LargeDeflection.width nn speed
  unfold exponent
  linarith [g.dp]

lemma Fine.floor (nn : 1 ≤ N) (speed : N^(-δ) ≤ Q) :
    radius N Q ≤ tolerance N ψ δ := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  exact (le_mul_of_one_le_right (Marks.radius_pos np qp).le
    (Real.one_le_rpow nn g.ep)).trans (g.width nn speed)

lemma Fine.early (nn : 1 ≤ N) (speed : N^(-2*δ) ≤ q) (fee : M ≤ N^δ) :
    M*radius N q/q ≤ N^(-(1/8:ℝ)) := by
  have np := zero_lt_one.trans_le nn
  have qp := (Real.rpow_pos_of_pos np _).trans_le speed
  have v : radius N q ≤ N^(-(1/2:ℝ)+δ) := by
    have z := LargeDeflection.width (δ:=2*δ) (ν:=0) (γ:=-(1/2:ℝ)+δ) nn
      (by rw [neg_mul] at speed;exact speed) (by linarith) (Q:=q)
    simpa [Marks.wide] using z
  calc
    _ ≤ N^δ * N^(-(1/2:ℝ)+δ) / N^(-2*δ) := by
      have i := Marks.radius_pos np qp
      gcongr
    _ ≤ _ := by
      rw [←Real.rpow_add np,←Real.rpow_sub np]
      exact Real.rpow_le_rpow_of_exponent_le nn (by linarith [g.fee])

lemma Fine.again (nn : 1 ≤ N) (z : Dominant N δ Q H) (hit : N^(varpi ψ) ≤ H*U) :
    N^(-2*exponent ψ δ) ≤ U := by
  have np := zero_lt_one.trans_le nn
  apply le_of_mul_le_mul_left _ ((Real.rpow_pos_of_pos np _).trans_le (z.height np))
  refine (mul_le_mul_of_nonneg_right (z.upper np) (by positivity)).trans (le_trans ?_ hit)
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by unfold exponent;linarith [g.dp])

lemma Fine.miss (nn : 1 < N) (z : Dominant N δ Q H) (pay : H*U ≤ N^(varpi ψ)) :
    U < N^(-ψ/40) := by
  have np := zero_lt_one.trans nn
  by_contra! contra
  have r := (mul_le_mul (z.height np) contra (by positivity)
    ((Real.rpow_pos_of_pos np _).le.trans (z.height np))).trans pay
  rw [←Real.rpow_add np] at r
  exact (Real.rpow_lt_rpow_of_exponent_lt nn (by linarith [g.small,g.bound,g.fee]) :
    N^(varpi ψ) < _).not_ge r

end
end CoulombR12.LargeDeflection
