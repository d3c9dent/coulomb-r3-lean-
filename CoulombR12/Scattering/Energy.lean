import CoulombR12.Scattering.Orbit

/-! Energy conservation on the full orbit and dimensionless speed bounds. -/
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

def energy (N : ℝ) (z : PhasePoint) := (1/2:ℝ)*‖z.2‖^2 + 2/(N*‖z.1‖)

@[simp] lemma energy_flip (N : ℝ) (z : PhasePoint) : energy N (flip z) = energy N z := by
  simp [energy,flip]

lemma energy_pos (hn : 0 < N) (hz : z.1 ≠ 0) : 0 < energy N z := by
  have := norm_pos_iff.mpr hz
  unfold energy;positivity

lemma conserved (hn : 0 < N) (hz : z.1 ≠ 0) (t : ℝ) :
    energy N (travel N z t) = energy N z := by
  let a := min 0 t
  let b := max 0 t
  obtain ⟨K,k,r,m,w⟩ := window hn hz (show a ≤ 0 from min_le_left ..)
    (show 0 ≤ b from le_max_left ..)
  have e : t ∈ Icc a b := ⟨min_le_right ..,le_max_right ..⟩
  have y : -a ∈ Icc 0 K.T := by rw [r];unfold a b;constructor <;> grind
  have d : t-a ∈ Icc 0 K.T := by rw [r];constructor <;> linarith [e.1,e.2]
  rw [w t e,← m,← k]
  exact K.energy_const y d

structure Scale (N : ℝ) (z : PhasePoint) (Q c C : ℝ) : Prop where
  size : 0 < N
  pin : z.1 ≠ 0
  speed : 0 < Q
  low : 0 < c
  high : 0 < C
  compare : c ≤ 4*C^2
  lower : c*Q^2 ≤ energy N z
  upper : Real.sqrt (2 * energy N z) ≤ C*Q

lemma natural (hn : 0 < N) (hz : z.1 ≠ 0) :
    Scale N z (Real.sqrt (2 * energy N z)) (1/2) 1 := by
  have p := energy_pos hn hz
  refine ⟨hn,hz,by positivity,by norm_num,by norm_num,by norm_num,?_,by rw [one_mul]⟩
  rw [Real.sq_sqrt (by positivity)]
  linarith

lemma Scale.reverse (d : Scale N z Q c C) : Scale N (flip z) Q c C :=
  ⟨d.size,d.pin,d.speed,d.low,d.high,d.compare,by rw [energy_flip];exact d.lower,
    by rw [energy_flip];exact d.upper⟩

end
end CoulombR12.Scattering
