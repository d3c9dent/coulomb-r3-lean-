import CoulombR12.Outer.Switch

/-! The centre has strictly positive physical mass. Its inverse costs one logarithm times the initial speed over the peak. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.PhysicalTime
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section3
open Passages Graph Angles Dates Outer
variable {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {cal : Calibration B} {e : LocalEdge P}

def central (cal : Calibration B) (u : Settings) (e : LocalEdge P) :=
  timeLaw29 (physical B u e) (band e (centralK cal))

def factor (cal : Calibration B) (u : Settings) (e : LocalEdge P) :=
  u.A * Real.log P.N / cal.lower * (e.initialScale / primary e)

theorem height (h : cal.Applies e) : 0 < primary e := by
  obtain ⟨F,q,_⟩ := h
  rw [show primary e = F.Dscale by rw [F.peak_eq,q]; rfl]
  exact F.Dscale_pos

theorem inverse_mass (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    0 < (physical B u e).real (band e (centralK cal)) ∧
    (physical B u e (band e (centralK cal)))⁻¹ ≤ ENNReal.ofReal (factor cal u e) := by
  let μ := physical B u e
  let J := band e (centralK cal)
  let _ := (h.omega B u e).finite
  have d := height app
  have q := h.pos e
  have a := u.ap
  have l := log_pos_of_three_le h.n₃
  have c := cal.lp
  have r := root_mass u h app
  have x : 0 < (u.A*Real.log P.N)⁻¹*(cal.lower*(primary e/e.initialScale)) := by positivity
  have p : 0 < μ.real J := x.trans_le r
  have y : ENNReal.ofReal (μ.real J) = μ J :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨p,?_⟩
  change (μ J)⁻¹ ≤ _
  rw [← y, ← ENNReal.ofReal_inv_of_pos p]
  apply ENNReal.ofReal_le_ofReal
  rw [← one_div]
  exact (one_div_le_one_div_of_le x r).trans_eq (by unfold factor; field_simp)

end
end CoulombR12.PhysicalTime
