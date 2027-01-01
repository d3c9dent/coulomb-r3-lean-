import CoulombR12.PhysicalTime.Mass

/-! Replace the artificial time by the physical central law, preserving graph mass. Cancelling the graph inverse gives a direct measure inequality. -/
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

theorem normalized (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    IsProbabilityMeasure (central cal u e) ∧
    central cal u e (band e (centralK cal)) = 1 ∧
    central cal u e ≤ ENNReal.ofReal (factor cal u e) • physical B u e := by
  let _ := (h.omega B u e).finite
  obtain ⟨p,r⟩ := inverse_mass u h app
  have nz : physical B u e (band e (centralK cal)) ≠ 0 := by
    intro v
    simp [measureReal_def,v] at p
  refine ⟨by unfold central; infer_instance,?_,?_⟩
  · rw [central,timeLaw29,ite_eq_right nz]
    exact ProbabilityTheory.cond_apply_self nz (measure_ne_top _ _)
  intro E
  rw [central,timeLaw29,ite_eq_right nz,ProbabilityTheory.cond_apply (band_meas ..),
    smul_apply,smul_eq_mul]
  exact mul_le_mul' r (measure_mono inter_subset_right)

def weighted (cal : Calibration B) (u : Settings) (e : LocalEdge P) :=
  ENNReal.ofReal (Graph.total B u e P.t₁) • central cal u e

theorem switch (u : Settings) (h : Graph.Setup P) (app : cal.Applies e) :
    let a := ENNReal.ofReal (Graph.total B u e P.t₁)
    weighted cal u e univ = a ∧
    a⁻¹ • weighted cal u e = central cal u e ∧
    a⁻¹ • weighted cal u e ≤ ENNReal.ofReal (factor cal u e) • physical B u e := by
  obtain ⟨m,_,r⟩ := normalized u h app
  have hp := h.total_pos B u e (show P.t₁ ∈ Icc 0 P.t₁ from
    ⟨by rw [← h.h0]; exact P.ht,le_rfl⟩)
  dsimp only [weighted]
  rw [smul_apply,smul_eq_mul,measure_univ,mul_one,smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,one_smul]
  exact ⟨rfl,rfl,r⟩

end
end CoulombR12.PhysicalTime
