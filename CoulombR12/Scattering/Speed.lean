import CoulombR12.Scattering.Limits

/-! Escape at linear speed and the exact energy identity for the two limiting speeds. -/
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

lemma Scale.escape (d : Scale N z Q c C) :
    Tendsto (fun t => ‖(travel N z t).1‖) atTop atTop := by
  have cp := d.low
  have qp := d.speed
  have p := d.high
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop
    (by positivity : 0 < c/(2*C)*Q))
  exact d.large.mono fun _ v => (d.side v.1 v.2 le_rfl).1

theorem energy_limit (hn : 0 < N) (hz : z.1 ≠ 0) :
    ‖outgoing N z‖ ^ 2 = 2 * energy N z := by
  have d := natural hn hz
  have g : Tendsto (fun t => 2/(N*‖(travel N z t).1‖)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (d.escape.const_mul_atTop hn)
  have h := (tendsto_const_nhds.mul (d.limit.norm.pow 2)
    (a:=(1/2:ℝ))).add g
  have k : Tendsto (fun t => energy N (travel N z t)) atTop (𝓝 (energy N z)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun t => (conserved hn hz t).symm)
  have eq := tendsto_nhds_unique h k
  linarith

theorem speeds (hn : 0 < N) (hz : z.1 ≠ 0) :
    ‖outgoing N z‖ = Real.sqrt (‖z.2‖^2+4/(N*‖z.1‖)) ∧
    ‖incoming N z‖ = Real.sqrt (‖z.2‖^2+4/(N*‖z.1‖)) := by
  have p := norm_pos_iff.mpr hz
  have eq : 2 * energy N z = ‖z.2‖^2+4/(N*‖z.1‖) := by unfold energy; ring
  have h := energy_limit hn (z:=flip z) hz
  rw [energy_flip] at h
  rw [← eq,← energy_limit hn hz,Real.sqrt_sq (norm_nonneg _),incoming,norm_neg]
  exact ⟨rfl,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.trans (energy_limit hn hz).symm)⟩

end
end CoulombR12.Scattering
