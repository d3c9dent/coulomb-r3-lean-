import CoulombR12.JumpArc.Peaks

/-! Matching the physical pulse profile with the fixed calibration constants. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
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

structure Match (cal : Calibration B) (f : Profile P e.left e.right) : Prop where
  speed : f.Q = e.initialScale
  lower : f.c = cal.c
  upper : f.C = cal.C
  ratio : f.Cq = cal.Cq
  endtime : f.stop = B.T
  cell : f.lag = Passages.cell B.T B.L0
  deflect : pulseTheta P.N f.p f.Q ≤ cal.theta
  width : f.h ≤ cal.H

lemma match_of (h : cal.Applies e) : ∃ f : Profile P e.left e.right, Match cal f := by
  obtain ⟨f,q,l,u,v,t,d,b,c⟩ := h
  exact ⟨f,q,l,u,v,t,d,b,c⟩

lemma Match.mass (h : Match cal f) : f.K₂ = cal.K2 := by
  rw [Profile.K₂,Calibration.K2,h.endtime,h.cell,h.lower]

def raw (P : GroupSystem n) (e : LocalEdge P) (s : ℝ) :=
  P.r e.left e.right s + ‖P.vRel e.left e.right s‖ +
    (Real.sqrt (P.N * P.r e.left e.right s))⁻¹

def range (B : VlasovBackground) (β : ℝ) :=
  2*TreeVolume.spanR B β + (Real.sqrt (TreeVolume.infR B β))⁻¹

lemma range_one (B : VlasovBackground) (β : ℝ) : 1 ≤ range B β := by
  unfold range
  linarith [(TreeVolume.boundsR B β).1,inv_nonneg.mpr (Real.sqrt_nonneg (TreeVolume.infR B β))]

lemma raw_bound (h : TreeVolume.Ranges P B A β e.left e.right s) :
    raw P e s ≤ range B β := by
  have a : TreeVolume.infR B β / P.N ≤ P.r e.left e.right s := h.phase.1
  have u : P.r e.left e.right s ≤ TreeVolume.spanR B β := h.phase.2.1
  have v : ‖P.vRel e.left e.right s‖ ≤ TreeVolume.spanR B β := h.phase.2.2
  rw [div_le_iff₀' P.hN] at a
  rw [raw,range,two_mul]
  exact add_le_add (add_le_add u v) (inv_anti₀
    (Real.sqrt_pos.mpr (TreeVolume.boundsR B β).2) (Real.sqrt_le_sqrt a))

def coeff (cal : Calibration B) (C₇ : ℝ) :=
  24 * (slope cal.c C₇ ^ 3)⁻¹ * cal.theta

def perturb (cal : Calibration B) (C₇ : ℝ) :=
  2 + B.L0 * (cal.C*(1+C₇/cal.c))*5

def inner (cal : Calibration B) (C₇ : ℝ) :=
  (1+coeff cal C₇ * Real.exp (coeff cal C₇))*perturb cal C₇

def debit (cal : Calibration B) (C₇ : ℝ) :=
  2 + 4*cal.K2*cal.theta + cal.K2 / slope cal.c C₇ + C₇ + inner cal C₇

def heightCost (cal : Calibration B) (C₇ : ℝ) :=
  Intercept.cost C₇ (slope cal.c C₇/2) cal.theta

def speedCost (cal : Calibration B) (β : ℝ) :=
  1 + 6 * (range B β * cal.Cq)^2

lemma inner_pos (cal : Calibration B) (m : 1 ≤ C₇) :
    0 < inner cal C₇ := by
  have u := zero_lt_one.trans_le m
  have h := slope_pos cal.cp u.le
  unfold inner perturb coeff
  positivity [B.hL0,cal.Cp,cal.cp,cal.tp]

end
end CoulombR12.CoreEstimate
