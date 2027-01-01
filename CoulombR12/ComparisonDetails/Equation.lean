import CoulombR12.Route.Flow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Integral and differential equations on the signed interval, simultaneously at every tree vertex. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ComparisonDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
variable {N K L C D r R t b a η ρ T δ : ℝ}
set_option synthInstance.maxSize 8192

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem equation (d : Route.Frame V a T) (p : V → RoughPin) (v : V)
    (h : t ∈ Icc (-a) T) :
    d.run p v t = d.initial p v + ∫ s in (0:ℝ)..t, ((d.run p v s).2,
      d.B.value s (d.run p v s).1 + d.g.force v s) :=
  (d.B.flow d.reg.origin (d.g.integrable v)).equation _ _ h

theorem differential (d : Route.Frame V a T) (p : V → RoughPin) (v : V) :
    ∀ᵐ t : ℝ, t ∈ Ioo (-a) T →
      HasDerivAt (d.run p v) ((d.run p v t).2,d.B.value t (d.run p v t).1 + d.g.force v t) t := by
  have h := d.reg.origin
  have c : ContinuousOn (d.run p v) (Icc (-a) T) :=
    (d.B.flow h (d.g.integrable v)).continuousOn _
  have ht := h.1.trans h.2
  have i := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
    (d.B.phase_integrable (d.g.integrable v) c)
  filter_upwards [i.ae_hasDerivAt_integral] with t l u
  rw [uIcc_of_le ht] at l
  apply ((l (Ioo_subset_Icc_self u) 0 h).const_add (d.initial p v)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds u.1 u.2] with y hy
  exact equation d p v hy

theorem forest (d : Route.Frame V a T) (p : V → RoughPin) :
    ∀ᵐ t : ℝ, t ∈ Ioo (-a) T → ∀ v, HasDerivAt (d.run p v)
      ((d.run p v t).2,d.B.value t (d.run p v t).1 + d.g.force v t) t := by
  have e := ae_all_iff.mpr (differential d p)
  filter_upwards [e] with t ht u v
  exact ht v u

end
end CoulombR12.ComparisonDetails
