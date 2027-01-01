import CoulombR12.LargeDeflection.Radii

/-! The physical two-edge bound forces every other incident edge below the neighbor threshold. -/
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

variable (g : Fine ψ τ δ η)

include g in
lemma Fine.control (nn : 1 < N) (tr : Dominant N δ Q H) (wn : 0 ≤ Z)
    (hit : H ≤ N^δ * Q * Z) (cap : Z*J ≤ N^(1+ψ/8)) : J ≤ N^(ψ/4) := by
  have np := zero_lt_one.trans nn
  have w : N^(1-5*δ) ≤ Z := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np δ)
    rw [←Real.rpow_add np,show δ+(1-5*δ) = 1-4*δ by ring]
    exact ((tr.height np).trans hit).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) tr.speed) wn)
  by_contra! contra
  have h := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos w contra
    (by positivity) ((Real.rpow_pos_of_pos np _).trans_le w)
  rw [←Real.rpow_add np] at h
  have l := g.loss
  unfold varpi at l
  exact (Real.rpow_le_rpow_of_exponent_le nn.le
    (show 1+ψ/8 ≤ 1-5*δ+ψ/4 by linarith [g.dp])).not_gt (h.trans_le cap)

def Two (B : VlasovBackground) (A : Graph.Settings) (e : LocalEdge P) : Prop :=
  ∀ j : LocalEdge P, e.Adj j →
    weight e B.T A.Tbar A.A * weight j B.T A.Tbar A.A ≤ P.N^(1+A.ψ/8)

lemma two (tr : Graph.Setup P) (physical : Graph.Physical w B A₁ P)
    (tiny : w.p.deltaStar ≤ A₁.ψ/8) : Two B A₁ e :=
  fun j adj => (physical.pairs e j adj).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith [tr.n₃]) (by linarith))

structure Trigger (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M τ c q h : ℝ) (e : LocalEdge P) (y : Sample) : Prop
    extends Frame F S w cal A Λ d M τ q h e y where
  pair : Two F.base A e
  off : ¬marked F.base A.ψ e
  event : noMark e T A.Tbar A.A A.ψ (cell F.base.T F.base.L0) P.t₁
  fast : c*(S.s n)^2 < e.initialScale
  high : c*(S.s n)^4*effective P.N e.initialScale < primary e

variable (tr : Trigger F S cal₀ w A₁ Λ d M τ c q h e y₀)
include tr

lemma Trigger.bounds (cp : 0 < c) (floor : (n:ℝ)^(-δ) ≤ c*(S.s n)^4)
    (max : cal₀.theta^2 ≤ (n:ℝ)^δ) :
    Dominant P.N δ e.initialScale (primary e) := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (tr.reg.cert e tr.iso)
  refine dominant P.hN cp (S.pos n) (S.bound n) (by rw [tr.reg.size];exact floor)
    tr.fast (m.speed ▸ f.hQ1) tr.high ?_
  rw [←m.speed,←JumpTest.height m]
  have p : 0 < effective P.N f.Q := by unfold effective;positivity [P.hN,f.hQ]
  exact (f.deflection m.deflect).trans (mul_le_mul_of_nonneg_right
    (by rw [tr.reg.size];exact max) p.le)

lemma Trigger.neighbors (g : Fine A₁.ψ τ δ η)
    (b : Dominant P.N δ e.initialScale (primary e)) (lg : PairStage.Log cal₀ A₁ n δ) :
    low e T A₁.Tbar A₁.A (A₁.ψ/4) := by
  intro j adj
  exact g.control (by linarith [tr.reg.setup.n₃]) b measureReal_nonneg
    (PairStage.conversion tr.reg lg tr.iso) (tr.pair j adj)

end
end CoulombR12.LargeDeflection
