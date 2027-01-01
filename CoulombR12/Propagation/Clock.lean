import CoulombR12.Propagation.Fixed

/-! Translations, reflections and restrictions preserve the cell inequality on each interval of the elapsed axis. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Propagation
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3
open Repeat Sync Reduction.Blocks Exterior Diagonal Repetition
variable {V : Type} [Fintype V] {J₀ : ℕ}
variable {s S : ℝ} (c : Cells (Sym2 V) J₀) (u : Sym2 V → Slot s)
    {k : Kernel V}

omit [Fintype V] in
theorem inverse_distance (r : Slot s) (x z : ℝ) :
    |x-r.inverse z| = |r.clock x-z| := by
  have h : r.clock (r.inverse z) = z := by unfold Slot.clock Slot.inverse; split <;> ring
  exact (r.law.2 x (r.inverse z)).symm.trans (by rw [h])

def transport : Cells (Sym2 V) J₀ where
  pivot e := (u e).inverse (c.pivot e)
  tile e t := c.tile e ((u e).clock t)
  centre e i := (u e).inverse (c.centre e i)
  factor := c.factor
  floor := c.floor
  radius e t := c.radius e ((u e).clock t)
  measurable e := (c.measurable e).comp (u e).law.1.measurable
  local_le e t := by rw [inverse_distance]; exact c.local_le _ _
  far_le e t := by rw [inverse_distance]; exact c.far_le _ _

omit [Fintype V] in
theorem transport_moment (mk : ∀ e, Measurable (k e)) (e) :
    extraMoment (pulled u k) (transport c u) S e ≤ extraMoment k c s e := by
  have a := (u e).bound (fun t => ENNReal.ofReal (c.radius e t) * k e t)
    ((ENNReal.measurable_ofReal.comp (c.measurable e)).mul (mk e)) 0 S
  apply le_trans _ a.2.1
  apply lintegral_mono
  intro t
  by_cases h : t ∈ (u e).times <;> simp [pulled,Slot.pull,h,transport]

omit [Fintype V] in
theorem transport_mass (mk : ∀ e, Measurable (k e)) (e) :
    (∫⁻ t in Icc 0 S, adjusted (transport c u) (pulled u k) e t) ≤
      (∫⁻ t in Icc 0 s, adjusted c k e t) := by
  have a := (u e).bound _ (adjusted_meas c mk e) 0 S
  apply le_trans _ a.2.1
  apply lintegral_mono
  intro t
  by_cases h : t ∈ (u e).times <;> simp [pulled,Slot.pull,h,adjusted,transport]

end
end CoulombR12.Propagation
