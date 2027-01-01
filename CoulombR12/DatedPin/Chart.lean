import CoulombR12.DatedPin.Visit

/-! Volume coordinates for the parent phase, pin time and relative velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

abbrev Pin := PhasePoint × ℝ × R3

def recordPin (P : Density T) (a : Pin) : Seed :=
  let y := P.move 0 a.2.1 a.1
  ((a.2.1,y.1),y.2+a.2.2,y.2)

theorem shift_pair :
    MeasurePreserving (fun a : Pair => (a.1+a.2,a.1)) volume volume := by
  have f : MeasurePreserving (fun a : Pair => (a.1,a.1+a.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure R3)).skew_product (g:=fun y x => y+x)
      (measurable_fst.add measurable_snd)
      (Eventually.of_forall fun y => (measurePreserving_add_left volume y).map_eq)
  exact Measure.measurePreserving_swap.comp f

theorem preserves (P : Density T) : MeasurePreserving (recordPin P) volume volume := by
  have f : MeasurePreserving (fun a : ℝ × PhasePoint => (a.1,P.move 0 a.1 a.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g:=fun t => P.move 0 t)
      (meas_go P 0 measurable_const measurable_fst measurable_snd)
      (Eventually.of_forall fun s => (go_preserves P 0 s).map_eq)
  have a := ((f.prod (MeasurePreserving.id (volume : Measure R3))).comp
    (unassoc ℝ PhasePoint R3)).comp (switch PhasePoint ℝ R3)
  have b := ((MeasurePreserving.id (volume : Measure ℝ)).prod (assoc R3 R3 R3)).comp
    ((assoc ℝ PhasePoint R3).comp a)
  exact ((MeasurePreserving.id (volume : Measure Launch)).prod shift_pair).comp
    ((unassoc ℝ R3 Pair).comp b)

theorem recover (P : Density T) {s : ℝ} (hs : s ∈ Icc 0 T) (z : PhasePoint) (v : R3) :
    init P (recordPin P (z,s,v)) = (P.move s 0 (P.move 0 s z+(0,v)),z) := by
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  have f (a : PhasePoint) : a+(0,v) = (a.1,a.2+v) := Prod.ext (add_zero _) rfl
  simp only [init,recordPin,pre,Prod.mk.eta,f]
  rw [P.inverse_move h₀ hs z]

end
end CoulombR12.DatedPin
