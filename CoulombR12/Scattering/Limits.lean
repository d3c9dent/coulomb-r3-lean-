import CoulombR12.Scattering.Virial

/-! Both asymptotic relative velocities and a quantitative bound after a full outward leg. -/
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

def outgoing (N : ℝ) (z : PhasePoint) : R3 :=
  limUnder atTop (fun t => (travel N z t).2)

def incoming (N : ℝ) (z : PhasePoint) : R3 := - outgoing N (flip z)

lemma Scale.large (d : Scale N z Q c C) :
    ∀ᶠ t : ℝ in atTop, 0 < t ∧ ‖z.1‖ ≤ c/(4*C)*t*Q := by
  have p := d.low
  have q := d.speed
  have r := d.high
  filter_upwards [eventually_gt_atTop (0:ℝ),
    eventually_ge_atTop (‖z.1‖/(c/(4*C)*Q))] with t u v
  exact ⟨u,((div_le_iff₀ (by positivity)).mp v).trans_eq (by ring)⟩

lemma Scale.limit (d : Scale N z Q c C) :
    Tendsto (fun t => (travel N z t).2) atTop (𝓝 (outgoing N z)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε ep
  obtain ⟨h,⟨hp,g⟩,e⟩ := (d.large.and (eventually_gt_atTop (rate N Q c C / ε))).exists
  refine ⟨h,fun t th => (d.side hp g th).2.trans_lt ?_⟩
  exact (div_lt_iff₀ hp).mpr ((div_lt_iff₀ ep).mp e |>.trans_eq (mul_comm _ _))

lemma Scale.tail (d : Scale N z Q c C)
    (hp : 0 < H) (pin : ‖z.1‖ ≤ c/(4*C)*H*Q) :
    dist (travel N z H).2 (outgoing N z) ≤ rate N Q c C / H := by
  rw [dist_comm]
  exact le_of_tendsto (d.limit.dist tendsto_const_nhds)
    ((eventually_ge_atTop H).mono fun _ h => (d.side hp pin h).2)

lemma reversed (hn : 0 < N) (hz : z.1 ≠ 0) (ht : t ≤ 0) :
    travel N (flip z) (-t) = flip (travel N z t) := by
  obtain ⟨K,k,r,m,h⟩ := window hn hz ht le_rfl
  have e : -t ∈ Icc 0 K.T := ⟨neg_nonneg.mpr ht,by rw [r,zero_sub]⟩
  have u := backwards K e (show (0:ℝ) ∈ Icc 0 K.T from ⟨le_rfl,K.hT⟩)
  rw [h t ⟨le_rfl,ht⟩,sub_self]
  rwa [k,m,sub_zero] at u

theorem two_sided (hn : 0 < N) (hz : z.1 ≠ 0) :
    Tendsto (fun t => (travel N z t).2) atTop (𝓝 (outgoing N z)) ∧
    Tendsto (fun t => (travel N z t).2) atBot (𝓝 (incoming N z)) := by
  have d := natural hn hz
  refine ⟨d.limit,?_⟩
  refine (d.reverse.limit.neg.comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_le_atBot (0:ℝ)] with t ht
  change -(travel N (flip z) (-t)).2 = _
  rw [reversed hn hz ht]
  exact neg_neg _

end
end CoulombR12.Scattering
