import CoulombR12.Fork.Duration
import CoulombR12.Returns.Chart

/-! Fixing a terminal phase and varying the launch time reduces the occupation bound to total variation along one orbit. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fork
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
attribute [local irreducible] Density.move
variable {a b T s t u C M A q N R D r δ η p c d : ℝ} {P : Density T}
    {x v w y : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {H : Force T} {J : Set ℝ}
variable {l : Launch} {E : Set Launch}

def passing (P : Density T) (X : ℝ → PhasePoint) (x : R3) (p r t : ℝ) :=
  {l : ℝ × PhasePoint | l.1 ∈ Icc 0 T ∧ ‖distance P t l.2 X x l.1‖ ≤ p ∧
    r ≤ ‖(P.move t l.1 l.2).2-(X l.1).2‖}

theorem passing_meas (P : Density T) (h : Continuous X) (x : R3) (p r t : ℝ) :
    MeasurableSet (passing P X x p r t) := by
  have i : Continuous (fun l : ℝ × PhasePoint => P.move t l.1 l.2) :=
    P.move_cont continuous_const continuous_fst continuous_snd
  have j := h.comp (continuous_fst (Y:=PhasePoint))
  exact (measurable_fst measurableSet_Icc).inter ((measurableSet_le
    (i.fst.sub (j.fst.add continuous_const)).norm.measurable measurable_const).inter
    (measurableSet_le measurable_const (i.snd.sub j.snd).norm.measurable))

theorem passage (P : Density T) (h : Parent T D X) (ht : t ∈ Icc 0 T)
    (pn : 0 ≤ p) (rp : 0 < r) (ru : r ≤ 1) (x : R3) (z : PhasePoint) :
    volume {a | (a,z) ∈ passing P X x p r t} ≤
      ENNReal.ofReal (dwell (D+P.M*T) * p / r^2) := by
  obtain ⟨A,g⟩ := combined P ht z h
  exact duration (A:=A) (V:=fun a => (P.move t a z).2-(X a).2)
    (L:=distance P t z X x) g ((P.curve_cont t z).snd.sub h.cont.snd)
    (fun _ ha _ hb => step h ht ha hb)
    (add_nonneg h.nn (mul_nonneg P.m_nonneg (ht.1.trans ht.2))) pn rp ru

theorem dwell_on (P : Density T) (h : Parent T D X) (ht : t ∈ Icc 0 T)
    (pn : 0 ≤ p) (rp : 0 < r) (ru : r ≤ 1) (x : R3)
    {Q : Set PhasePoint} (m : MeasurableSet Q) :
    volume (passing P X x p r t ∩ (univ ×ˢ Q)) ≤
      ENNReal.ofReal (dwell (D+P.M*T) * p / r^2) * volume Q := by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm
    ((passing_meas P h.cont x p r t).inter (MeasurableSet.univ.prod m)),← setLIntegral_const,
    ← lintegral_indicator m]
  apply lintegral_mono
  intro z
  by_cases b : z ∈ Q
  · rw [indicator_of_mem b]
    exact le_trans (measure_mono (fun _ g => g.1)) (passage P h ht pn rp ru x z)
  rw [indicator_of_notMem b]
  exact le_trans (measure_mono (t:=∅) (fun _ g => b g.2.2)) measure_empty.le

end
end CoulombR12.Fork
