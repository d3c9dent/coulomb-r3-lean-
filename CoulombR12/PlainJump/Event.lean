import CoulombR12.PlainJump.Box

/-! Below the impulse cutoff, a central datum from either physical return direction passes the ordinary flight test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainJump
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

open PinMoment (pin)
open TreeVolume (pre spanR)
variable {y : PhasePoint × RoughPin} (fr : Frame F S w cal₀ A₁ Λ d M τ q h e y)

structure Event (B : VlasovBackground) (A : Graph.Settings)
    (τ ξ μ ν ρ : ℝ) (e : LocalEdge P) : Prop where
  tp : 0 < τ
  peak : 5*τ ≤ ξ
  mp : 0 ≤ μ
  vp : 0 ≤ ν
  rp : μ/2+3*τ ≤ ρ
  rv : ν+τ ≤ ρ
  big : P.N^ξ ≤ primary e
  low : Marks.low e B.T A.Tbar A.A μ
  hit : P.N^(-2*ν) ≤ secondary e (cell B.T B.L0)

lemma Event.pos (ev : Event B A₁ τ ξ μ ν ρ e) : 0 ≤ ρ := by
  linarith [ev.tp,ev.vp,ev.rv]

variable (ev : Event F.base A₁ τ ξ μ ν ρ e)
    (fees : Fees F w cal₀ (center cal₀ M) τ n)
    (tight : wide n ρ q ≤ q)

include fr ev fees tight in
lemma Frame.window (m : Match cal₀ f) :
    Input cal₀ f w.β (center cal₀ M) (pin y.2.1) (radius P.N q/q)
      (amount F.base w.β P.N (μ/2+τ) q) := by
  have fee : Fees F w cal₀ (center cal₀ M) τ P.N := by rw [fr.reg.size];exact fees
  exact setup fee.toSmall m ev.tp (ev.big.trans_eq (JumpTest.height m).symm) ev.peak fr.qp
    (by rw [m.speed]; exact fr.speed) (by linarith [ev.mp,ev.tp])
    (by linarith [ev.rp] : μ/2+τ+2*τ ≤ ρ) (by rw [fr.reg.size]; exact tight)
    fr.stamp (fr.close m) fr.raw fr.act (fr.control.external e μ ev.mp ev.low)

include fr ev fees tight in
theorem Frame.reading (small : wide n ρ q ≤ (n:ℝ)^(-2*τ)) (mu : μ ≤ ceiling τ)
    (paid : Marks.weight e T A₁.Tbar A₁.A ≤ P.N^(ceiling τ)) :
    Reading F cal₀ A₁ (cap cal₀ w) M τ ξ ρ (nearby F S τ n) n q h y := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have nn : 1 ≤ P.N := by linarith [fr.reg.setup.n₃]
  have low : Marks.low e T A₁.Tbar A₁.A (ceiling τ) :=
    fun i a => (ev.low i a).trans (Real.rpow_le_rpow_of_exponent_le nn mu)
  have a := fr.window ev fees tight m
  have k : Request F S w cal₀ A₁ f (center cal₀ M) (pin y.2.1) τ (μ/2+τ) ρ q h :=
    ⟨a,by rw [fr.reg.size];exact fees,fr.reg.size,fr.control,low,paid,fr.start,fr.qp,fr.hp,
      by rw [m.speed];exact fr.speed,by rw [JumpTest.height m];exact fr.height,
      (fr.reg.floor e).trans_eq m.speed.symm,by linarith [ev.mp,ev.tp],ev.mp.trans mu,
      by rw [fr.reg.size];exact small,ev.tp,by linarith [ev.rp,ev.tp]⟩
  have g := k.secondary ev.vp (ev.hit.trans_eq (nextPeak m).symm) ev.rv
  have t := fr.early ((Real.one_le_rpow nn (by linarith [ev.tp,ev.peak])).trans ev.big)
  rw [←fr.reg.size] at t
  rw [←fr.reg.size]
  have early : -(M*wide P.N ρ q/q) ≤ y.2.1 :=
    le_trans (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Marks.radius_pos P.hN fr.qp).le (Real.one_le_rpow nn ev.pos))
      fr.mp) fr.qp.le)) t
  have eq : y = (history P (pin y.2.1) e.left,y.2) := Prod.ext fr.root rfl
  refine Eq.mpr (congrArg (Reading F cal₀ A₁ (cap cal₀ w) M τ ξ ρ (nearby F S τ n) P.N q h) eq) ?_
  refine JumpReading.record a fr.domain early fr.qp fr.hp k.speed k.height k.cutoff
    (ev.big.trans_eq (JumpTest.height m).symm) fr.relative ?_
  rw [fr.relative]
  exact g

end
end CoulombR12.PlainJump
