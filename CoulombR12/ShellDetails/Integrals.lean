import CoulombR12.ShellDetails.Partition

/-! Measurability of the shells, integrability of the weighted test and exact splitting of the integral. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShellDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails ConcentrationDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {J : Set ℝ} {Y U : ℝ → R3}

structure Regular (s R : ℝ) (J : Set ℝ) (X V Y U : ℝ → R3) : Prop where
  rp : 0 < R
  r₁ : R ≤ 1
  mj : MeasurableSet J
  x : ContinuousOn X (Icc 0 s)
  v : ContinuousOn V (Icc 0 s)
  y : ContinuousOn Y (Icc 0 s)
  u : ContinuousOn U (Icc 0 s)

def weighted (R : ℝ) (X V Y U : ℝ → R3) (t : ℝ) :=
  (probeB R V U t ^ 2)⁻¹ * (probeR X Y t ^ 3)⁻¹

theorem closed (e : Regular s R J X V Y U) :
    IsClosed (probeSingleDomain X V Y U R s) :=
  isClosed_Icc.isClosed_le ((continuousOn_probeD e.rp e.v e.u).div_const 2)
    (continuousOn_probeR e.x e.y)

theorem piece (e : Regular s R J X V Y U) (k : ℕ) :
    MeasurableSet (part s R J X V Y U k) :=
  e.mj.inter (measurable_good e.rp e.x e.v e.y e.u _)

theorem moment_int (e : Regular s R J X V Y U) :
    IntegrableOn (weighted R X V Y U) (window s R J X V Y U) volume := by
  have l : probeSingleDomain X V Y U R s ⊆ Icc 0 s := inter_subset_left
  have k := isCompact_Icc.of_isClosed_subset (closed e) l
  have w : ContinuousOn (weighted R X V Y U) (probeSingleDomain X V Y U R s) :=
    ((((continuousOn_probeB (R:=R) e.v e.u).mono l).pow 2).inv₀
        (fun t _ => pow_ne_zero _ (probeB_pos e.rp V U t).ne')).mul
      ((((continuousOn_probeR e.x e.y).mono l).pow 3).inv₀
        (fun t ht => pow_ne_zero _ ((half_pos (probeD_pos e.rp V U t)).trans_le ht.2).ne'))
  exact (w.integrableOn_compact k).mono_set inter_subset_right

theorem split (e : Regular s R J X V Y U) {f : ℝ → ℝ}
    (i : IntegrableOn f (window s R J X V Y U) volume) :
    (∫ t in window s R J X V Y U, f t) =
      ∑ k ∈ indices R, ∫ t in part s R J X V Y U k, f t := by
  have m : MeasurableSet (window s R J X V Y U) := e.mj.inter (closed e).measurableSet
  have eq : (window s R J X V Y U).indicator f =
      fun t => ∑ k ∈ indices R, (part s R J X V Y U k).indicator f t :=
    funext (partition e.rp e.r₁ f)
  rw [←integral_indicator m,eq,integral_finsetSum _ (fun k _ =>
    (i.mono_set (sub k)).integrable_indicator (piece e k))]
  exact Finset.sum_congr rfl fun k _ => integral_indicator (piece e k)

end
end CoulombR12.ShellDetails
