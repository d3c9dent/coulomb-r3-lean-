import CoulombR12.FixedForce.Law
import CoulombR12.LowTree.Alarm
import CoulombR12.LowTree.Pin

/-! A fast isolated high-weight neighbour is centred and gives the Kepler input at its measured date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FixedForce
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move Returns.Force.go
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (mass impulseError)
open CoreEstimate (Input Motion ActualPair inner)
open Prescribed (spent distance)

open CoreForce (width width_pos growth bill tail)
open Marks (raw wide)
open Prescribed (Recipe)
open JumpScale (amount)
open JumpTest (center)
variable {β τ ξ ρ η χ μ : ℝ} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {d : ℝ} {cal₀ : Calibration F.base}
    {W₀ : Returns.Weights} {S : Returns.Threshold W₀ (Initial.law F.extended)}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable (nn : 1 ≤ N) (xp : 0 ≤ ξ) (tp : 0 < τ) (low : N^(-ξ) ≤ Q)

open PinMoment (pin)
open LowTree (Pin)

structure Strong (B : VlasovBackground) (A : Graph.Settings) (τ ξ δ : ℝ) (e : LocalEdge P) :
    Prop where
  regime : Regime τ ξ δ
  lower : P.N^δ ≤ Marks.weight e B.T A.Tbar A.A
  upper : Marks.weight e B.T A.Tbar A.A ≤ P.N^(δ+2*τ)
  fast : P.N^(-ξ) ≤ e.initialScale
  light : Marks.low e B.T A.Tbar A.A (2*ξ)
  ordinary : ¬Marks.marked B A.ψ e
  iso : Isolated B e A.ε

variable (reg : Dates.Ready cal₀ A w.p Λ d M P) (major : CrudeMark.Major cal₀ A τ n)
    (st : Strong F.base A τ ξ δ e)

include st reg major in
lemma high : P.N^(5*τ) ≤ primary e := by
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  have y := mul_le_mul st.fast st.lower (Real.rpow_pos_of_pos P.hN _).le
    (reg.setup.pos e).le
  have q := y.trans (CrudeMark.upper_mass reg major st.iso)
  rw [← Real.rpow_add P.hN] at q
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN τ)
  rw [←Real.rpow_add P.hN]
  exact (Real.rpow_le_rpow_of_exponent_le nn
    (by linarith [st.regime.tp,st.regime.coarse,st.regime.lower] : τ+5*τ ≤ -ξ+δ)).trans q

include st reg major in
lemma centre : Dates.centred F.base A e := by
  have nn : 1 ≤ P.N := by linarith [reg.setup.n₃]
  exact ⟨st.iso,(Real.rpow_le_rpow_of_exponent_le nn
    (by linarith [A.pp,st.regime.tp] : -A.ψ/100 ≤ 5*τ)).trans (high reg major st),
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith [st.regime.dp] : -(1/10:ℝ) ≤ δ)).trans
      (st.lower.trans (reg.setup.physical reg.test e))⟩

variable {y : PhasePoint × RoughPin}
    (fr : Pin F S w cal₀ A Λ d M τ e.initialScale e y)
    (bd : y.2.1 ∈ Dates.band e M)
    (fees : JumpScale.Fees F w cal₀ (center cal₀ M) τ n)
    (funds₀ : Funds cal₀ (center cal₀ M) w.β τ n)

include st fr bd major fees in
lemma input (m : CoreEstimate.Match cal₀ f) :
    Input cal₀ f w.β (center cal₀ M) (pin y.2.1) (radius P.N f.Q/f.Q)
      (amount F.base w.β P.N (ξ+τ) f.Q) := by
  have nn : 1 ≤ P.N := by linarith [fr.reg.setup.n₃]
  have g := st.regime
  have h := st.fast
  rw [←m.speed] at h
  have t := tight (ρ:=ξ+τ+2*τ) nn h (by linarith [g.coarse,g.small])
  have u := fr.control.external e _ (show 0 ≤ 2*ξ by linarith [g.nonneg]) st.light
  rw [mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at u
  exact PlainJump.setup (by rw [fr.reg.size];exact fees.toSmall) m g.tp
    ((high fr.reg major st).trans_eq (JumpTest.height m).symm) le_rfl f.hQ
    ⟨le_rfl,by linarith [f.hQ]⟩ (by linarith [g.nonneg,g.tp]) le_rfl t
    fr.stamp (JumpTest.close (M:=M) m fr.stamp ((Moments.band_pin m.speed bd).trans
      (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+3) f.h_pos.le)))
    fr.raw fr.act u

end
end CoulombR12.FixedForce
