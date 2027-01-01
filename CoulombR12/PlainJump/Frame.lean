import CoulombR12.PlainJump.Second

/-! A central reading and its original trajectory, with the initial support and the exact dyadic scales. -/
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
variable {y : PhasePoint × RoughPin}

structure Frame (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M τ q h : ℝ) (e : LocalEdge P) (y : PhasePoint × RoughPin) : Prop where
  reg : Dates.Ready cal A w.p Λ d M P
  act : Actual F.base P
  control : ForceGap.Control F.base w A τ P
  start : ∀ i, history P 0 i ∈ Initial.inner F S n
  iso : Isolated F.base e A.ε
  qp : 0 < q
  hp : 0 < h
  speed : e.initialScale ∈ Icc q (2*q)
  height : primary e ∈ Icc h (2*h)
  mp : 0 ≤ M
  time : y.2.1 ∈ Dates.band e M ∩ Dates.domain A e
  raw : TreeVolume.Ranges P F.base A.A w.β e.left e.right (pin y.2.1)
  root : y.1 = history P (pin y.2.1) e.left
  relative : (pre y.2).2 = history P (pin y.2.1) e.right-history P (pin y.2.1) e.left

def size (cal : Calibration B) (w : Coordinates.Range) (M : ℝ) :=
  max (center cal M) (2*(CoreEstimate.range B w.β * cal.Cq))

theorem size_pos (cal : Calibration B) (w : Coordinates.Range) (M : ℝ) :
    0 < size cal w M :=
  lt_max_of_lt_right (mul_pos two_pos (mul_pos (zero_lt_one.trans_le (CoreEstimate.range_one B w.β))
    (zero_lt_one.trans_le cal.cq)))

variable (fr : Frame F S w cal₀ A₁ Λ d M τ q h e y)
include fr

lemma Frame.stamp : pin y.2.1 ∈ Icc 0 P.t₁ :=
  ⟨le_max_right ..,max_le fr.time.2.2 fr.reg.date.le⟩

lemma Frame.domain : y.2.1 ∈ Icc (-A₁.Tbar) T :=
  ⟨(neg_le_neg (min_le_left ..)).trans fr.time.2.1,fr.time.2.2.trans fr.reg.stop⟩

lemma Frame.close (m : Match cal₀ f) :
    P.r e.left e.right (pin y.2.1) ≤ center cal₀ M*f.p :=
  JumpTest.close (M:=M) m fr.stamp ((Moments.band_pin m.speed fr.time.1).trans
    (mul_le_mul_of_nonneg_right (by linarith : M ≤ M+3) f.h_pos.le))

lemma Frame.early (one : 1 ≤ primary e) :
    -(M*radius n q/q) ≤ y.2.1 := by
  rw [←fr.reg.size]
  exact (Measured.in_band (fr.reg.cert e fr.iso) one fr.qp fr.speed.1 fr.mp fr.time.1 fr.time.2.2).1

lemma Frame.lower :
    scaleP n q h / 2 ≤ ‖(pre y.2).2.1‖ ∧ q/cal₀.Cq ≤ TreeVolume.scale n (pre y.2).2 := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (fr.reg.cert e fr.iso)
  have b : f.Q ∈ Icc q (2*q) := by rw [m.speed];exact fr.speed
  have l := JumpReading.dyadic P.hN fr.qp fr.hp b
    (show f.Dscale ∈ Icc h (2*h) by rw [JumpTest.height m]; exact fr.height)
  rw [←f.relations.1] at l
  have u := JumpReading.scale_eq fr.relative
  rw [←fr.reg.size]
  have c := (f.hq _ fr.stamp).1
  rw [m.ratio] at c
  exact ⟨(l.1.trans (f.minimum _ fr.stamp)).trans_eq u.1.symm,
    ((div_le_div_of_nonneg_right b.1 (zero_le_one.trans cal₀.cq)).trans c).trans_eq u.2.symm⟩

end
end CoulombR12.PlainJump
