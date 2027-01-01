import CoulombR12.Units.Evolution
import CoulombR12.Returns.Conditions

/-! Conjugation at arbitrary launch and observation times, including t < s. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
open CoulombR3.Section4.MeanField (Evolution)
open CoulombR3.Section4.Units (Clock phase frame scaled cancel undo phase_inverse phase_apply
  density_law reverse_law)
namespace Units
open Returns
variable {T S b s t r R d η k : ℝ} {P : Density T} {Q : Density S}

def physical (P : Density T) : Evolution T where
  f := P.f
  Φ := P.move 0
  joint := P.move_cont continuous_const continuous_fst continuous_snd

theorem valid_physical (P : Density T) (tp : 0 ≤ T) : (physical P).Valid12 P := by
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr tp
  refine ⟨fun _ _ => rfl,P.move_self h₀,fun _ ht => P.move_ode h₀ ht,
    fun _ ht => P.move_preserves h₀ ht,?_⟩
  intro t ht
  have hp := P.move_preserves h₀ ht
  refine ⟨hp.measurable,?_⟩
  change Measure.map (P.move 0 t) (phaseDensity (P.f 0)) = phaseDensity (P.f t)
  ext E hE
  rw [Measure.map_apply hp.measurable hE,phaseDensity,phaseDensity,
    withDensity_apply _ (hp.measurable hE),withDensity_apply _ hE,
    ← lintegral_indicator (hp.measurable hE),← lintegral_indicator hE]
  let f := E.indicator (fun z => ENNReal.ofReal (P.f t z))
  have hm : Measurable f := (P.jet.slice ht).measurable.ennreal_ofReal.indicator hE
  have he : ∫⁻ z, f (P.move 0 t z) = ∫⁻ z, f z := by
    rw [← lintegral_map hm hp.measurable,hp.map_eq]
  refine Eq.trans ?_ he
  apply lintegral_congr
  intro z
  simp only [f,indicator,P.move_conserves h₀ ht]; rfl

theorem origin_conjugate (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    Q.move 0 t (phase b z) = phase b (P.move 0 (b^3*t) z) := by
  have a := frame_valid (valid_physical P h.start.le) h eq
  have e := Main.characteristic_agrees a le_rfl (valid_physical Q h.stop.le) ht
  exact (congrFun e (phase b z)).trans (CoulombR3.Section4.Units.frame_curve _ h t z)

theorem move_conjugate (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (z : PhasePoint) :
    Q.move s t (phase b z) = phase b (P.move (b^3*s) (b^3*t) z) := by
  have hp := left_mem_Icc.mpr h.start.le
  have hq := left_mem_Icc.mpr h.stop.le
  let w := P.move (b^3*s) 0 z
  have a : Q.move 0 s (phase b w) = phase b z :=
    (origin_conjugate h eq hs w).trans (congrArg _ (P.inverse_move (h.mem hs) hp z))
  rw [← a,Q.move_comp hq hs ht,origin_conjugate h eq ht]
  exact congrArg _ (P.move_comp (h.mem hs) hp (h.mem ht) z)

theorem launch_back (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (x v : R3) :
    phase b⁻¹ (Q.move s t (x,v)) = P.move (b^3*s) (b^3*t) (b^2 • x,b⁻¹ • v) := by
  have a := move_conjugate h eq hs ht (phase b⁻¹ (x,v))
  rw [undo h.pos] at a
  rw [a,cancel h.pos,phase_inverse h.pos]

theorem pre_back (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 S) (x v : R3) :
    phase b⁻¹ (pre Q (s,x) v) = pre P (b^3*s,b^2 • x) (b⁻¹ • v) := by
  have e := launch_back h eq hs (left_mem_Icc.mpr h.stop.le) x v
  rw [mul_zero] at e
  exact e

theorem pos_back (h : Clock b T S) (eq : Q.f = scaled b P.f)
    (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S) (x v : R3) :
    b^2 • pos Q ((s,x),t) v = pos P ((b^3*s,b^2 • x),b^3*t) (b⁻¹ • v) := by
  have e := launch_back h eq hs ht x v
  rw [phase_inverse h.pos] at e
  exact congrArg Prod.fst e

end Units
end
end CoulombR12
