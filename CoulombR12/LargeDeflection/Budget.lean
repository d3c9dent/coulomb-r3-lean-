import CoulombR12.LargeDeflection.Return

/-! Uniform logarithmic losses and the exponent obtained by adding both time regions. -/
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

def stripLength (N δ : ℝ) := N^(-(1/8:ℝ)+δ)
def ratio (N ψ δ : ℝ) := N^(-alpha ψ δ/3)

lemma ext_pos (np : 0 < N) (B : VlasovBackground) (β ψ τ : ℝ) :
    0 < external B β N ψ τ :=
  mul_pos (Marks.const_pos ..) (Real.rpow_pos_of_pos np _)

lemma duration (np : 0 < N) (zp : 0 < Z) (l : 2/Z ≤ N^δ) :
    N^(-(1/8:ℝ)) - -(N^(-(1/8:ℝ))) ≤ Z*stripLength N δ := by
  unfold stripLength
  rw [Real.rpow_add np,mul_comm (N^(-(1/8:ℝ))) (N^δ),←mul_assoc]
  rw [div_le_iff₀ zp,mul_comm (N^δ) Z] at l
  exact (by linarith : N^(-(1/8:ℝ)) - -(N^(-(1/8:ℝ))) ≤ 2*N^(-(1/8:ℝ))).trans
    (mul_le_mul_of_nonneg_right l (by positivity))

variable (g : Fine ψ τ δ η)
include g

lemma Fine.ext (nn : 1 ≤ N) (fee : Marks.constant B β ≤ N^δ) :
    external B β N ψ τ ≤ tolerance N ψ δ := by
  have np := zero_lt_one.trans_le nn
  refine (mul_le_mul_of_nonneg_right fee (Real.rpow_nonneg np.le (-(1/2:ℝ)+(ψ/8+τ)))).trans ?_
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le nn (by linarith [g.bound,g.small,g.tiny,g.dp])

omit g in
lemma fit (nn : 1 ≤ N) (two : 2 ≤ N^δ) (cost : C ≤ N^δ) (dn : 0 ≤ D)
    (short : D ≤ tolerance N ψ δ) :
    C*(tolerance N ψ δ+D) ≤ N^(-alpha ψ δ) := by
  have np := zero_lt_one.trans_le nn
  have rp : 0 < tolerance N ψ δ := Real.rpow_pos_of_pos np _
  calc
    _ ≤ N^δ*(N^δ*tolerance N ψ δ) :=
      mul_le_mul cost ((show tolerance N ψ δ+D ≤ 2*tolerance N ψ δ by linarith).trans
        (mul_le_mul_of_nonneg_right two rp.le)) (by positivity) (by positivity)
    _ = _ := by
      unfold tolerance alpha
      rw [←Real.rpow_add np,←Real.rpow_add np]
      congr 1
      ring

lemma Fine.narrow (nn : 1 ≤ N) (two : 2 ≤ N^δ) (cp : 0 < C) (cost : C⁻¹ ≤ N^δ)
    (dn : 0 ≤ D) (short : D ≤ tolerance N ψ δ) (speed : N^(-2*δ) ≤ q) :
    tolerance N ψ δ+D ≤ C*q := by
  apply (inv_mul_le_iff₀ cp).mp
  exact (fit nn two cost dn short).trans
    ((Real.rpow_le_rpow_of_exponent_le nn
      (show -alpha ψ δ ≤ -2*δ by unfold alpha;linarith [g.loss,g.dp])).trans speed)

lemma Fine.sum (nn : 1 ≤ N) (qp : 0 < q) (qu : q ≤ 1) (hl : N^(1-5*δ) ≤ h)
    (cn : 0 ≤ C) (_dn : 0 ≤ D) (fee : (C+D)*Real.log N ≤ N^δ) :
    C * Real.log N * (q^3/h) * stripLength N δ + D * Real.log N * ratio N ψ δ / h ≤
      N^(-1-varpi ψ/6+η) := by
  have np := zero_lt_one.trans_le nn
  have lp := Real.log_nonneg nn
  have hp := (Real.rpow_pos_of_pos np _).trans_le hl
  have l : stripLength N δ ≤ ratio N ψ δ := Real.rpow_le_rpow_of_exponent_le nn
    (by unfold alpha;linarith [g.bound,g.dp])
  have p : 0 < stripLength N δ := Real.rpow_pos_of_pos np _
  have y := p.trans_le l
  have u : q^3 ≤ 1 := pow_le_one₀ qp.le qu
  calc
    _ ≤ C * Real.log N * (1/h) * ratio N ψ δ + D * Real.log N * ratio N ψ δ / h := by gcongr
    _ = ((C+D)*Real.log N)*ratio N ψ δ/h := by ring
    _ ≤ N^δ * ratio N ψ δ/N^(1-5*δ) := by gcongr
    _ ≤ _ := by
      unfold ratio
      rw [←Real.rpow_add np,←Real.rpow_sub np]
      exact Real.rpow_le_rpow_of_exponent_le nn (by unfold alpha;linarith [g.dp,g.charge])

end
end CoulombR12.LargeDeflection
