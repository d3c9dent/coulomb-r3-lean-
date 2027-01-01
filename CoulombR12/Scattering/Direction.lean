import CoulombR12.Scattering.Speed

/-! A single choice of sign for the time and velocity, with uniform estimates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.Scattering
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open KeplerVolume (state run tendsto_run)
variable {K : KeplerSolution} {N h a b s t u Q H c C p R T : ℝ}
    {x v W : R3} {z : PhasePoint}

/-- True denotes the outgoing side. -/
def direction (k : Bool) (H : ℝ) := if k then H else -H

def velocity (N : ℝ) (z : PhasePoint) (k : Bool) :=
  if k then outgoing N z else incoming N z

lemma Scale.both (d : Scale N z Q c C)
    (hp : 0 < H) (pin : ‖z.1‖ ≤ c/(4*C)*H*Q) (k : Bool) :
    dist (travel N z (direction k H)).2 (velocity N z k) ≤ rate N Q c C / H := by
  cases k
  · have g := d.reverse.tail hp pin
    have e := reversed d.size d.pin (neg_nonpos.mpr hp.le)
    rw [neg_neg] at e
    rw [e] at g
    change dist (travel N z (-H)).2 (-outgoing N (flip z)) ≤ _
    rw [← dist_neg_neg,neg_neg]
    exact g
  exact d.tail hp pin

lemma velocity_sq (hn : 0 < N) (hz : z.1 ≠ 0) (k : Bool) :
    ‖velocity N z k‖ ^ 2 = 2 * energy N z := by
  cases k
  · change ‖-outgoing N (flip z)‖ ^ 2 = _
    rw [norm_neg,energy_limit hn (show (flip z).1 ≠ 0 from hz),energy_flip]
  exact energy_limit hn hz

lemma Scale.velocity_norm (d : Scale N z Q c C) (k : Bool) :
    Real.sqrt (2*c)*Q ≤ ‖velocity N z k‖ ∧ ‖velocity N z k‖ ≤ C*Q := by
  have ep := d.low
  have qp := d.speed
  have e := velocity_sq d.size d.pin k
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity),e]
    linarith only [d.lower]
  simpa only [← e,Real.sqrt_sq (norm_nonneg _)] using d.upper

theorem Scale.for_solution (d : Scale N z Q c C)
    (hs : s ∈ Icc 0 K.T) (hb : b ∈ Icc 0 K.T) (hn : K.N = N)
    (hz : state K s = z) (k : Bool) (time : b-s = direction k H)
    (hp : 0 < H) (pin : ‖z.1‖ ≤ c/(4*C)*H*Q) :
    dist (K.v b) (velocity N z k) ≤ rate N Q c C / H := by
  have u := step K hs hb
  rw [hn,hz,time] at u
  have h := d.both hp pin k
  rw [u] at h
  exact h

end
end CoulombR12.Scattering
