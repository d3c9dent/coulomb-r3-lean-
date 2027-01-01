import CoulombR12.JumpTest.Gate

/-! Recover the Kepler comparison and the corrected signal from stopped data. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open Returns (Weights Threshold)
open PinDensity (nearby scaleP Reading)
open JumpScale (Report Fees Request)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}

variable (reg : Dates.Ready cal₀ A₁ w.p Λ d M P)
    (sz : Scale A₁ τ ξ μ ρ) (ev : Event F.base A₁ τ ξ μ ρ e)
    (act : Actual F.base P) (z₀ : ForceGap.Control F.base w A₁ τ P)
    (fees : Fees F w cal₀ (center cal₀ M) τ n)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (m : Match cal₀ f)
    (qp : 0 < q) (hp : 0 < h) (box : e.initialScale ∈ Icc q (2*q))
    (top : primary e ∈ Icc h (2*h)) (hs : s ∈ Icc 0 P.t₁)
    (min₀ : P.r e.left e.right s ≤ center cal₀ M*f.p)
    (ran : TreeVolume.Ranges P F.base A₁.A w.β e.left e.right s)

include reg sz ev act z₀ fees ini m qp hp box top hs min₀ ran in
theorem obtain_report :
    Request F S w cal₀ A₁ f (center cal₀ M) s τ (μ/2+τ) ρ q h ∧
      Report F S e s q h τ ρ (cap cal₀ w) := by
  have fee : Fees F w cal₀ (center cal₀ M) τ P.N := by rw [reg.size];exact fees
  have x : f.Q ∈ Icc q (2*q) := by rwa [m.speed]
  have y := reg.test.marked_bound ev.mark
  have a := JumpScale.setup fee.toSmall m sz.tp (ev.big.trans_eq (height m).symm) sz.peak qp x
    ((reg.floor e).trans_eq m.speed.symm)
    (by linarith [sz.mp,sz.rp,sz.ru]) hs min₀ ran act (z₀.external e μ sz.mp ev.low)
  have k : Request F S w cal₀ A₁ f (center cal₀ M) s τ (μ/2+τ) ρ q h :=
    ⟨a,fee,reg.size,z₀,y.2,y.1,ini,qp,hp,x,by rwa [height m],
      (reg.floor e).trans_eq m.speed.symm,by linarith [sz.mp,sz.tp],
      by linarith [sz.high],sz.tiny,by linarith [sz.rp]⟩
  refine ⟨k,?_⟩
  rcases ev.proof with ⟨fast,ss,r₀⟩|⟨u,p,ss,r₀⟩
  · exact k.incoming ev.mark fast ((nextPeak m).trans_le ss) r₀
  exact k.secondary p (ss.trans_eq (nextPeak m).symm) r₀

end
end CoulombR12.JumpTest
