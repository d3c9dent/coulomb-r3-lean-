import CoulombR3.Section4.EnergyCurrent
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
namespace CoulombR3.Section4.Energy
open Section1 Section2 Section2.Particles Section3 Section3.Orbit Section3.Stop 
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 80000
open Quadratic Matching Averages
open scoped RealInnerProductSpace
variable {n m k j : ℕ} {a b c d l r s t u v C D L K R S T ε η δ p : ℝ}
    {B : ExtendedBackground} {x y : State n} {z w : PhasePoint}
    {X Y Z W : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace W] {μ : Measure X} {ν : Measure Y} {π : Measure (X × Y)}
variable {ρ : Measure PhasePoint} {q : PhasePoint × PhasePoint} {G : Background.Solution a T}

open ProbabilityTheory TreeVolume
abbrev Edge (n : ℕ) := Fin n × Fin n
variable {e f : Edge n}


def ends (e : Edge n) (x : State n) : DoublePhase := (x e.1,x e.2)
def link (e : Edge n) (x : State n) := pe (x e.1) (x e.2)

lemma pick_two {i j : Fin n} (ρ : Measure X) [IsProbabilityMeasure ρ] (ne : i ≠ j) :
    MeasurePreserving (fun x : Fin n → X => (x i,x j)) (copies ρ n) (ρ.prod ρ) := by
  have m (i : Fin n) := measurePreserving_eval (fun _ => ρ) i
  have h := (iIndepFun_pi (μ:=fun _ : Fin n => ρ) (X:=fun _ => id)
    (fun _ => measurable_id.aemeasurable)).indepFun ne
  exact ⟨(m i).measurable.prodMk (m j).measurable,
    (h.map_prod_eq_prod_map_map (m i).measurable.aemeasurable (m j).measurable.aemeasurable).trans
      (congrArg₂ Measure.prod (m i).map_eq (m j).map_eq)⟩

lemma pair_pick (B : ExtendedBackground) (ne : e.1 ≠ e.2) :
    MeasurePreserving (ends e) (samples B (Fin n)) (twin B 0) := by
  have := prob (origin B)
  exact pick_two (law B 0) ne

lemma link_nn (e : Edge n) (x : State n) : 0 ≤ link e x := pe_nn ..
lemma link_m (e : Edge n) : Measurable (link e) :=
  by unfold link pe;fun_prop

lemma diag (x : State n) (e : Edge n) (h : e.1 = e.2) : link e x = 0 := by
  simp [link,pe,h]

lemma link_moment (B : ExtendedBackground) (e : Edge n) (p0 : 0 < p) (p3 : p < 3) :
    Integrable (fun x => link e x ^ p) (samples B (Fin n)) ∧
    (∫ x, link e x ^ p ∂samples B (Fin n)) ≤ momentCap B p := by
  by_cases a : e.1 = e.2
  · simp only [diag _ _ a,Real.zero_rpow p0.ne',integral_zero]
    exact ⟨integrable_const _,zero_le_one.trans (cap_one _ _)⟩
  have m := pair_pick B a
  obtain ⟨h,b⟩ := moment (origin B) p0 p3
  exact ⟨(m.integrable_comp (pair_meas _).aestronglyMeasurable).mpr h,
    (moved m (pair_meas p)).le.trans b⟩

lemma link_l2 (B : ExtendedBackground) (e : Edge n) :
    MemLp (link e) 2 (samples B (Fin n)) ∧ variance (link e) (samples B (Fin n)) ≤ momentCap B 2 := by
  have k := link_moment B e (p:=2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at k
  exact ⟨(memLp_two_iff_integrable_sq (link_m e).aestronglyMeasurable).mpr k.1,
    (variance_le_expectation_sq (link_m e).aestronglyMeasurable).trans k.2⟩

end
end CoulombR3.Section4.Energy
