import CoulombR12.CycleCentre.Transfer

/-! A Borel majorant on the old coordinates from a weighted integral on the relocated ones. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCentre
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

set_option linter.unusedSectionVars false
open Interior (size size_center)
open Projection (Hull)
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {R S : Set (PhasePoint × (PhasePoint × Y))} {u : Set (PhasePoint × Y)}
    {f : PhasePoint × Y → ℝ≥0∞} {g : PhasePoint × (PhasePoint × Y) → ℝ≥0∞}
    {D C r : ℝ≥0∞} {t : ℝ} {p z : PhasePoint} {y : Y}

variable {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [StandardBorelSpace Y]
    {W : Set X} {left : X → PhasePoint × Y} {root : X → PhasePoint}

def admitted (W : Set X) (left : X → PhasePoint × Y) (root : X → PhasePoint) (t : ℝ) :=
  {x : PhasePoint × PhasePoint × Y | ∃ w ∈ W, left w = x.2 ∧ x.1 ∈ closedBall (root w) t}

theorem result (ν : Measure Y) [SFinite ν] (m : MeasurableSet W)
    (ml : Measurable left) (mr : Measurable root) (tp : 0 < t) (mf : Measurable f)
    (a : ∀ p y, volume {z | (p,z,y) ∈ admitted W left root t} ≤ size t * C)
    (b : Allows ν (admitted W left root t) f D) :
    ∃ g : PhasePoint × Y → ℝ≥0∞, Measurable g ∧
      (∫⁻ x, g x ∂(volume.prod ν)) ≤ C * D ∧
      ∀ w ∈ W, ∀ r, (∀ p ∈ closedBall (root w) t, r ≤ f (p,(left w).2)) → r ≤ g (left w) := by
  have : StandardBorelSpace PhasePoint := standardBorel_of_polish
  let H := {x : PhasePoint × X | x.2 ∈ W ∧ dist x.1 (root x.2) ≤ t}
  let h (x : PhasePoint × X) := (x.1,left x.2)
  have mh : MeasurableSet H := (measurable_snd m).inter
    (measurableSet_le (measurable_fst.dist (mr.comp measurable_snd)) measurable_const)
  have u : h '' H = admitted W left root t := by
    ext ⟨p,x⟩
    constructor
    · rintro ⟨⟨q,w⟩,⟨l,d⟩,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (q,left w) = (p,x) from e)
      exact ⟨w,l,rfl,d⟩
    rintro ⟨w,l,e,d⟩
    exact ⟨(p,w),⟨l,d⟩,Prod.ext rfl e⟩
  have : SFinite (volume : Measure PhasePoint) := inferInstance
  have : SFinite ((volume : Measure PhasePoint).prod ν) := inferInstance
  have : SFinite ((volume : Measure PhasePoint).prod ((volume : Measure PhasePoint).prod ν)) :=
    Measure.prod.instSFinite
  obtain ⟨U,v⟩ := Projection.project (g:=h) ((volume : Measure PhasePoint).prod ((volume : Measure PhasePoint).prod ν)) mh
    (show Measurable h from measurable_fst.prodMk (ml.comp measurable_snd))
  rw [u] at v
  refine ⟨back t U f,back_m v.meas mf,transfer v tp mf a b,?_⟩
  intro w hw r hr
  exact credit (root w) _ tp fun p hp => ⟨v.sub ⟨w,hw,rfl,hp⟩,hr p hp⟩

end
end CoulombR12.CycleCentre
