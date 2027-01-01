import CoulombR12.Scattering.Direction
import CoulombR12.KeplerDetails.Motion

/-! A single all-time motion through the measured pin, with classical derivatives and both temporal limits. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EncounterDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3
open Scattering
open KeplerVolume (state)
open scoped Interval RealInnerProductSpace
variable {t σ N Q A p r s H P : ℝ} {z : PhasePoint} {x v : R3}

def motion (N : ℝ) (z : PhasePoint) (σ t : ℝ) := travel N z (t-σ)

lemma shift {f : ℝ → R3} {y : R3} (h : HasDerivAt f y (t-σ)) :
    HasDerivAt (fun u => f (u-σ)) y t := by
  simpa only [one_smul,Function.comp_def] using
    h.scomp t ((hasDerivAt_id' t).sub_const σ)

theorem travel_equations (hn : 0 < N) (hz : z.1 ≠ 0) (t : ℝ) :
    (travel N z t).1 ≠ 0 ∧
    HasDerivAt (fun u => (travel N z u).1) (travel N z t).2 t ∧
    HasDerivAt (fun u => (travel N z u).2) ((2/N) • coulombK (travel N z t).1) t := by
  let a := min t 0 - 1
  let b := max t 0 + 1
  have l : a < t := by unfold a;linarith [min_le_left t (0:ℝ)]
  have u : t < b := by unfold b;linarith [le_max_left t (0:ℝ)]
  obtain ⟨K,h,e,_,f⟩ := window hn hz (show a ≤ 0 by unfold a;linarith [min_le_right t (0:ℝ)])
    (show 0 ≤ b by unfold b;linarith [le_max_right t (0:ℝ)])
  have c : t-a ∈ Ioo 0 K.T := by rw [e];exact ⟨sub_pos.mpr l,sub_lt_sub_right u _⟩
  have p := KeplerDetails.equations c
  have q : ∀ᶠ y in 𝓝 t, travel N z y = state K (y-a) :=
    by filter_upwards [Icc_mem_nhds l u] with y b using f y b
  rw [f t ⟨l.le,u.le⟩]
  refine ⟨norm_pos_iff.mp (K.hz_pos _ (Ioo_subset_Icc_self c)),?_,?_⟩
  · exact (shift p.1).congr_of_eventuallyEq (q.mono fun y r => congrArg Prod.fst r)
  have d := shift p.2
  rw [KeplerDetails.force,h] at d
  exact d.congr_of_eventuallyEq (q.mono fun y r => congrArg Prod.snd r)

theorem solution (hn : 0 < N) (hz : z.1 ≠ 0) (σ : ℝ) :
    motion N z σ σ = z ∧
    (∀ t, (motion N z σ t).1 ≠ 0 ∧
      HasDerivAt (fun u => (motion N z σ u).1) (motion N z σ t).2 t ∧
      HasDerivAt (fun u => (motion N z σ u).2) ((2/N) • coulombK (motion N z σ t).1) t) ∧
    Tendsto (fun t => (motion N z σ t).2) atTop (𝓝 (outgoing N z)) ∧
    Tendsto (fun t => (motion N z σ t).2) atBot (𝓝 (incoming N z)) := by
  obtain ⟨K,_,_,k,b⟩ := horizon hn hz (show (0:ℝ) ≤ 0 from le_rfl)
  obtain ⟨l,r⟩ := two_sided hn hz
  refine ⟨by rw [motion,sub_self,b 0 ⟨le_rfl,le_rfl⟩,k],?_,?_,?_⟩
  · intro t
    obtain ⟨p,f,g⟩ := travel_equations hn hz (t-σ)
    exact ⟨p,shift f,shift g⟩
  · have u : Tendsto (fun t => t-σ) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop (a+σ)] with t h using le_sub_iff_add_le.mpr h
    exact l.comp u
  have u : Tendsto (fun t => t-σ) atBot atBot := by
    apply Filter.tendsto_atBot.2
    intro a
    filter_upwards [eventually_le_atBot (a+σ)] with t h using sub_le_iff_le_add.mpr h
  exact r.comp u

end
end CoulombR12.EncounterDetails
