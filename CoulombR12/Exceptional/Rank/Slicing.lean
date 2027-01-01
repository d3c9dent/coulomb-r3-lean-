import CoulombR12.Exceptional.Rank.Residual

/-! Slicing by an input velocity direction or by the launch date. An
average over unit translations avoids any choice of angular coordinates. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

theorem translate_test {E F : Set (ℝ × R3)} (m : MeasurableSet E) (n : MeasurableSet F)
    {f : ℝ → R3} (c : Continuous f)
    (sub : ∀ t ∈ Icc 0 T, ∀ v, ‖v+f t‖ < R → (t,v+f t) ∈ E → ‖v‖ < D ∧ (t,v) ∈ F) :
    (launches T R).real E ≤ (launches T D).real F := by
  let A := Icc 0 T ×ˢ ball (0:R3) R
  let B := Icc 0 T ×ˢ ball (0:R3) D
  have g : MeasurePreserving (fun e : ℝ × R3 => (e.1,e.2+f e.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g:=fun s x => x + f s)
      (measurable_snd.add (c.measurable.comp measurable_fst))
      (Eventually.of_forall fun s => (measurePreserving_add_right volume (f s)).map_eq)
  have eq (R : ℝ) (E : Set Launch) (m : MeasurableSet E) :
      (launches T R) E = volume (E ∩ Icc 0 T ×ˢ ball (0:R3) R) := by
    rw [launches,times,velocities,Measure.prod_restrict,Measure.restrict_apply m]
    rfl
  have a : MeasurableSet (E ∩ A) := m.inter (measurableSet_Icc.prod measurableSet_ball)
  have s : (fun e : ℝ × R3 => (e.1,e.2+f e.1)) ⁻¹' (E ∩ A) ⊆ F ∩ B := by
    intro e h
    have z := sub _ h.2.1 _ (mem_ball_zero_iff.mp h.2.2) h.1
    exact ⟨z.2,h.2.1,mem_ball_zero_iff.mpr z.1⟩
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [eq _ _ m,eq _ _ n,←g.measure_preimage a.nullMeasurableSet]
  exact measure_mono s

theorem sliced_bound {F : Set Launch} (m : MeasurableSet F)
    (e : ∀ v ∈ ball (0:R3) R, (times T).real ((fun t => (t,v)) ⁻¹' F) ≤ C) :
    (launches T R).real F ≤ (velocities R).real univ * C := by
  have b := fibre_bound (μ:=velocities R) (ν:=times T) (m.preimage measurable_swap)
    ((ae_restrict_mem measurableSet_ball).mono e)
  rwa [Measure.measurePreserving_swap.measureReal_preimage m.nullMeasurableSet] at b

theorem average_axis {E : Set R3} (m : MeasurableSet E) (w : R3) (hw : ‖w‖ ≤ 1)
    (e : ∀ v : R3, (times 1).real {r | v+r • w ∈ E} ≤ C) :
    (velocities R).real E ≤ (velocities (R+1)).real univ * C := by
  let F := {z : ℝ × R3 | z.2 + z.1 • w ∈ E}
  have n : MeasurableSet F := m.preimage (measurable_snd.add (measurable_fst.smul measurable_const))
  have g : (launches 1 R).real (univ ×ˢ E) ≤ (launches 1 (R+1)).real F := by
    apply translate_test (MeasurableSet.univ.prod m) n (f:=fun t => t • w) (by fun_prop)
    intro t ht v h z
    refine ⟨?_,z.2⟩
    have i := norm_sub_le_norm_add v (t • w)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at i
    linarith [mul_le_mul ht.2 hw (norm_nonneg _) zero_le_one]
  rw [launches,measureReal_prod_prod,times,measureReal_restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_mul] at g
  exact g.trans (sliced_bound n (fun v _ => e v))

theorem real_time_mono {E : Set ℝ} (h : volume E ≠ ⊤) (T : ℝ) :
    (times T).real E ≤ volume.real E :=
  ENNReal.toReal_mono h (Measure.restrict_le_self _)

end Rank
end Exceptional
end
end CoulombR12
