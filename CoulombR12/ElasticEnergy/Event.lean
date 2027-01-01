import CoulombR12.ElasticEnergy.Output

/-! A high unmarked secondary visit whose first pin is past the initial core belongs to the elastic return set. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticEnergy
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
open CoreEstimate (Motion)
variable {K' : KeplerSolution} {α r₁ r₂ : ℝ}
    (d₁ : Input cal₀ f β C₇ s H G)
    (m₁ : Motion F.base cal₀ f s β K)
    (m₂ : Motion F.base cal₀ f s β K')
    (hb : b ∈ Icc 0 P.t₁) (db : |b-s| = H)

open PlainJump (Event Frame)
open ElasticVolume (covers allowed)
open PinMoment (pin)
variable {y : KeplerVolume.Sample}
    (fr : Frame F S w cal₀ A₁ Λ d M τ q h e y)
    (ev : Event F.base A₁ τ ξ μ ν ρ e)
    (fees : Fees F w cal₀ (center cal₀ M) τ n)
    (tight : wide n ρ q ≤ q) (small : wide n ρ q ≤ (n:ℝ)^(-α))
    (off : ¬Marks.marked F.base A₁.ψ e)
    (buf : Buffer F S ((n:ℝ)^(-α)) n)

include fr ev fees tight small off buf in
theorem elastic (ap : 0 ≤ α) (lim : τ+4*α ≤ 1/2)
    (c : 16/slope cal₀.c (center cal₀ M) ≤ (n:ℝ)^τ) (late : radius n q / q ≤ y.2.1) :
    covers T n (scaleP n q h) q τ
      (allowed F S (bound F.base w.β cal₀) (Initial.lag F) ((n:ℝ)^(-α)) n) y := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have h₀ := fr.window ev fees tight m
  have nn : 1 ≤ P.N := by linarith [h₀.size]
  have ss : f.ss ≤ 1 := (JumpTest.nextPeak m).trans_le
    ((fr.reg.facts e off fr.iso).cap.trans
      (Real.rpow_le_one_of_one_le_of_nonpos nn (by linarith [A₁.pp])))
  obtain ⟨k,v,leg,db,lag,b⟩ := full h₀.toCenter h₀.actual.stop nn ev.vp
    (ev.hit.trans_eq (JumpTest.nextPeak m).symm)
  obtain ⟨K,all⟩ := CoreEstimate.simultaneous h₀
  have jr := all leg
  have speed : f.Q ∈ Icc q (2*q) := by rw [m.speed];exact fr.speed
  have height : f.Dscale ∈ Icc h (2*h) := by rw [JumpTest.height m];exact fr.height
  have fee : Fees F w cal₀ (center cal₀ M) τ P.N := by rw [fr.reg.size];exact fees
  have cost := JumpScale.allow fee.step nn fr.qp (speed.1.trans f.hQ1) speed.1
    (by linarith [ev.mp,ev.tp] : 0 ≤ μ/2+τ) (by linarith [ev.tp,ev.rp] : μ/2+τ+τ ≤ ρ) ev.rv
  have l : radius P.N q / q ≤ y.2.1 := by rw [fr.reg.size]; exact late
  have x : y.2.1 = pin y.2.1 := (max_eq_left (h₀.toCenter.short.le.trans l)).symm
  have hit := launch h₀ leg.mid db all leg leg.last lag (l.trans_eq x) ss buf fr.start fr.raw
    (by rw [fr.reg.size];exact c) lim
    ((Real.rpow_le_rpow_of_exponent_le nn (by linarith : -2*α ≤ -α)).trans_eq
      (by rw [fr.reg.size]))
    ((add_le_add (add_le_add le_rfl b) le_rfl).trans (cost.trans (by rw [fr.reg.size];exact small)))
  have p : heightCost cal₀ (center cal₀ M) * Real.log P.N * f.p ≤
      scaleP P.N q h * P.N^τ := by
    apply JumpScale.pin fee.log
    rw [f.relations.1];exact (JumpReading.dyadic P.hN fr.qp fr.hp speed height).2
  refine ⟨k,?_⟩
  have k₁ := read (D₀:=PinDensity.duration T (radius P.N q/q) k) h₀ leg.mid
    fr.root x fr.relative jr rfl p hit
  rw [fr.reg.size] at k₁
  exact k₁

end
end CoulombR12.ElasticEnergy
