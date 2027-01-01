import CoulombR12.Scattering.Radius
import CoulombR12.Isometries.Pair
import CoulombR3.Section2.RoughSO3

/-! Measurability by two genuine limits, first mesh refinement, then escape to infinity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ScatteringLaw
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Scattering
variable {N t u Q H c C p A B R T : ℝ} {x y v w : R3} {z : PhasePoint} {k : Bool}

open KeplerVolume (state run)

def advance (N t : ℝ) (z : PhasePoint) :=
  if z.1 = 0 then 0 else travel N z t

lemma scheme (hn : 0 < N) (hz : z.1 ≠ 0) (ht : 0 ≤ t) :
    Tendsto (fun m => run N t m z) atTop (𝓝 (travel N z t)) := by
  obtain ⟨K,kn,kt,hs,h⟩ := horizon hn hz ht
  rw [h t ⟨ht,le_rfl⟩]
  have l := KeplerVolume.tendsto_run K (show (0:ℝ) ∈ Icc 0 K.T from ⟨le_rfl,K.hT⟩)
    (show t ∈ Icc 0 K.T from ⟨ht,kt.ge⟩)
  simpa only [kn,hs,sub_zero] using l

lemma advance_meas (hn : 0 < N) (ht : 0 ≤ t) :
    Measurable (advance N t) := by
  let f (m : ℕ) (z : PhasePoint) := if z.1 = 0 then (0:PhasePoint) else run N t m z
  apply measurable_of_tendsto_metrizable (f:=f)
  · intro m
    exact Measurable.ite (measurable_fst (measurableSet_singleton (0:R3))) measurable_const
      (KeplerVolume.run_vol N t m).measurable
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases h : z.1 = 0
  · simp only [f,advance,h,↓reduceIte];exact tendsto_const_nhds
  simpa [f,advance,h] using scheme hn h ht

def forward (N : ℝ) (z : PhasePoint) :=
  if z.1 = 0 then (0:R3) else outgoing N z

lemma forward_meas (hn : 0 < N) : Measurable (forward N) := by
  apply measurable_of_tendsto_metrizable (f:=fun m : ℕ => fun z => (advance N m z).2)
    (fun _ => (advance_meas hn (by positivity)).snd)
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases h : z.1 = 0
  · simp only [forward,advance,h,↓reduceIte];exact tendsto_const_nhds
  simpa only [forward,advance,h,↓reduceIte,comp_def] using
    (two_sided hn h).1.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

/-- The scattering map is set to zero on the excluded zero-position fibre. -/
def jump (N : ℝ) (k : Bool) (z : PhasePoint) :=
  if z.1 = 0 then (0:R3) else velocity N z k

theorem jump_meas (hn : 0 < N) (k : Bool) : Measurable (jump N k) := by
  cases k
  · have e : jump N false = fun z => -forward N (Scattering.flip z) := by
      funext z;by_cases h : z.1 = 0 <;> simp [jump,forward,Scattering.flip,h,velocity,incoming]
    rw [e]
    exact ((forward_meas hn).comp (measurable_fst.prodMk measurable_snd.neg)).neg
  exact forward_meas hn

end
end CoulombR12.ScatteringLaw
