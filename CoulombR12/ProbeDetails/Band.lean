import CoulombR12.ProbeDetails.Duration
import CoulombR3.Section1.ProbeMeasurable

/-! The measurable part of a speed band used by the inverse power tests. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def good (s R Q : ℝ) (X V Y U : ℝ → R3) :=
  band s R Q V U ∩ {t | probeD R V U t / 2 ≤ probeR X Y t}

theorem measurable_good (rp : 0 < R)
    (x : ContinuousOn X (Icc 0 s)) (v : ContinuousOn V (Icc 0 s))
    (y : ContinuousOn Y (Icc 0 s)) (u : ContinuousOn U (Icc 0 s)) (Q : ℝ) :
    MeasurableSet (good s R Q X V Y U) := by
  have r := (continuousOn_probeR x y).measurable_piecewise
    (continuousOn_const (c:=(0:ℝ))) measurableSet_Icc
  have d := (continuousOn_probeD rp v u).measurable_piecewise
    (continuousOn_const (c:=(0:ℝ))) measurableSet_Icc
  have b := (continuousOn_probeB (R:=R) v u).measurable_piecewise
    (continuousOn_const (c:=(0:ℝ))) measurableSet_Icc
  have m := ((measurableSet_Icc (a:=(0:ℝ)) (b:=s)).inter
    ((measurableSet_lt (measurable_const (a:=Q/2)) b).inter
      (measurableSet_le b (measurable_const (a:=Q))))).inter
    (measurableSet_le (d.div_const 2) r)
  convert m using 1
  ext t
  by_cases h : t ∈ Icc 0 s <;> simp only [good,band,mem_inter_iff,mem_ofPred_eq,h,Set.piecewise,ite_true,ite_false,
    true_and,false_and]

theorem lower {Q : ℝ} (rp : 0 < R) (h : t ∈ good s R Q X V Y U) :
    R/(2*Q) ≤ probeR X Y t := by
  have p := probeB_pos rp V U t
  have q : probeB R V U t ≤ Q := h.1.2.2
  refine le_trans ?_ h.2
  unfold probeD
  rw [show R / probeB R V U t / 2 = R/(2*probeB R V U t) by ring]
  exact div_le_div_of_nonneg_left rp.le (by positivity) (by gcongr)

end
end CoulombR12.ProbeDetails
