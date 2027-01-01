import CoulombR12.Returns.TwoFlights

/-! Change to two phases at the first time and to their relative displacement.
All rearrangements of coordinates and all translations have Jacobian one. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

namespace Chart

variable (X Y Z V : Type) [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z] [MeasureSpace V]
  [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
  [SFinite (volume : Measure Z)] [SFinite (volume : Measure V)]

omit [SFinite (volume : Measure X)] in
theorem assoc : MeasurePreserving (fun a : (X × Y) × Z => (a.1.1,a.1.2,a.2)) volume volume :=
  measurePreserving_prodAssoc volume volume volume

omit [SFinite (volume : Measure X)] in
theorem unassoc : MeasurePreserving (fun a : X × Y × Z => ((a.1,a.2.1),a.2.2)) volume volume :=
  MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc volume volume volume)

theorem switch : MeasurePreserving (fun a : X × Y × Z => (a.2.1,a.1,a.2.2)) volume volume :=
  (assoc Y X Z).comp (((Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).prod
    (MeasurePreserving.id (volume : Measure Z))).comp (unassoc X Y Z))

theorem shuffle : MeasurePreserving (fun a : (X × Y) × (Z × V) =>
    ((a.1.1,a.2.1),(a.1.2,a.2.2))) volume volume :=
  (unassoc X Z (Y × V)).comp (((MeasurePreserving.id (volume : Measure X)).prod
    (switch Y Z V)).comp (assoc X Y (Z × V)))

theorem diff : MeasurePreserving (fun a : R3 × R3 => (a.1-a.2,a.2)) volume volume := by
  have j : MeasurePreserving (fun a : R3 × R3 => (a.1,a.2-a.1)) volume volume :=
    (MeasurePreserving.id (volume : Measure R3)).skew_product (g:=fun y x => x-y)
      (measurable_snd.sub measurable_fst)
      (Eventually.of_forall fun y => by
        simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-y)).map_eq)
  exact Measure.measurePreserving_swap.comp (j.comp Measure.measurePreserving_swap)

abbrev Twin := PhasePoint × PhasePoint
abbrev Dates := ℝ × ℝ
abbrev Mark := R3 × Test

def pack (a : Dates × Twin) : Mark :=
  (a.2.1.1-a.2.2.1,((a.1.1,a.2.2.1),a.1.2),a.2.1.2,a.2.2.2)

theorem time_order : MeasurePreserving (fun a : Dates × R3 => ((a.1.1,a.2),a.1.2)) volume volume :=
  (unassoc ℝ R3 ℝ).comp (((MeasurePreserving.id (volume : Measure ℝ)).prod
    Measure.measurePreserving_swap).comp (assoc ℝ ℝ R3))

theorem pack_preserves : MeasurePreserving pack volume volume := by
  have f := ((diff.prod (MeasurePreserving.id (volume : Measure Pair))).comp
    (shuffle R3 R3 R3 R3))
  have a := (MeasurePreserving.id (volume : Measure Dates)).prod f
  have b := (unassoc Dates Pair Pair).comp a
  have c := ((switch Dates R3 R3).prod (MeasurePreserving.id (volume : Measure Pair))).comp b
  have d := (assoc R3 (Dates × R3) Pair).comp c
  exact ((MeasurePreserving.id (volume : Measure R3)).prod
    (time_order.prod (MeasurePreserving.id (volume : Measure Pair)))).comp d

variable (P : Density T) (H G : Force T)

def both (s : ℝ) (w : Twin) := (H.go P 0 s w.1,G.go P 0 s w.2)
def initial (e : Twin × Dates) := pack (e.2,both P H G e.2.1 e.1)

theorem go_preserves (s : ℝ) : MeasurePreserving (H.go P 0 s) volume volume := by
  by_cases h : 0 ≤ T
  · rw [show H.go P 0 s = H.go P 0 (Density.clip h s).val by
      funext z
      rw [H.go_eq P (left_mem_Icc.mpr h) (Density.clip h s).property,Force.go,
        dite_eq_left h,Density.clip_eq _ (left_mem_Icc.mpr h)]
      rfl]
    exact H.preserves P (left_mem_Icc.mpr h) (Density.clip h s).property
  rw [show H.go P 0 s = id by funext z; rw [Force.go,dite_eq_right h];rfl]
  exact MeasurePreserving.id _

theorem both_meas : Measurable (fun a : Dates × Twin => both P H G a.1.1 a.2) :=
  ((H.continuous_go P continuous_const continuous_fst.fst continuous_snd.fst).prodMk
    (G.continuous_go P continuous_const continuous_fst.fst continuous_snd.snd)).measurable

theorem initial_preserves : MeasurePreserving (initial P H G) volume volume := by
  have a : MeasurePreserving (fun e : Dates × Twin => (e.1,both P H G e.1.1 e.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure Dates)).skew_product
      (g:=fun t => both P H G t.1) (both_meas P H G)
      (Eventually.of_forall fun t => ((go_preserves P H t.1).prod (go_preserves P G t.1)).map_eq)
  exact pack_preserves.comp (a.comp Measure.measurePreserving_swap)

end Chart

end Returns
end
end CoulombR12
