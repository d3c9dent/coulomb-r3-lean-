import CoulombR12.ElasticCost.Price

/-! The time split is exhaustive on the original history for every shell satisfying the speed cutoff. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticCost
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
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}
open PlainJump (Frame Event ceiling)
open TreeVolume (spanR Ed)
open Volume (laws tagged paired)
open Coordinates.Range (Branch)
open FirstEquality (power power_le power_plus)
variable {H₁ : Full n} {br : Branch H₁} {L₁ : Volume.Shell br} {j₁ : Ed br}
    {J : Set (Sym2 (Fin n))} {Y : Set (PhasePoint × RoughPin)} {θ : ℝ}
open ElasticEnergy (Buffer)
open ElasticVolume (allowed covers)
variable {α ζ : ℝ} (bd : PlainPrice.Bounds F S w cal₀ A₁ M τ n)

variable (bnd : Bounds F S w cal₀ M τ α n)
    (op : ¬tagged J br j₁) (ord : j₁.val ∈ br.order.forest.edgeSet) (out : ¬paired br j₁)
    (qp : 0 < q) (hp : 0 < h)

variable {y : PhasePoint × RoughPin}

include bd bnd in
lemma cover (fr : Frame F S w cal₀ A₁ Λ d M τ q h e y)
    (off : ¬Marks.marked F.base A₁.ψ e) (ev : Event F.base A₁ τ ξ μ ν ρ e)
    (low : P.N^(-4*τ) ≤ e.initialScale)
    (small : 5*τ ≤ α) (slack : -1+2*ρ+5*τ ≤ -2*α) :
    y ∈ region F S w cal₀ A₁ Λ d M τ q h α n := by
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  rcases le_total y.2.1 (radius n q/q) with q₁|q₁
  · exact Or.inl ⟨P,e,fr,(Real.one_le_rpow (by rw [fr.reg.size];exact nn)
      (by linarith [ev.peak,ev.tp])).trans ev.big,q₁⟩
  rw [fr.reg.size] at low
  have w₀ := narrow nn (by linarith [bd.fee.slow]) fr.qp (low.trans fr.speed.2) small slack
  exact Or.inr ⟨P,e,fr,ElasticEnergy.elastic fr ev bd.fee w₀.1 w₀.2 off bnd.buf
    bnd.ap.le bnd.lim bnd.c q₁⟩

end
end CoulombR12.ElasticCost
