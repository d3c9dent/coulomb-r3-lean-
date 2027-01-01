import CoulombR12.Fork.Track
import CoulombR12.Returns.Chart

/-! Thicken only the launch position. The change from the artificial displacement and the relative velocity to the terminal phase has Jacobian one. -/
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

def base (X : ℝ → PhasePoint) (x : R3) (a : ℝ) : PhasePoint := ((X a).1+x,(X a).2)
def child (P : Density T) (X : ℝ → PhasePoint) (x : R3) (l : Launch) (t : ℝ) :=
  P.move l.1 t (base X x l.1 + (0,l.2))
def send (P : Density T) (X : ℝ → PhasePoint) (x : R3) (t : ℝ) (v : R3 × Launch) :=
  (v.2.1,P.move v.2.1 t (base X x v.2.1 + (v.1,v.2.2)))

theorem base_cont (h : Continuous X) (x : R3) : Continuous (base X x) :=
  (h.fst.add continuous_const).prodMk h.snd

theorem free_preserves (P : Density T) (ht : t ∈ Icc 0 T) (a : ℝ) :
    MeasurePreserving (P.move a t) volume volume := by
  have g := ht.1.trans ht.2
  have e : P.move a t = P.move (Density.clip g a).val t := by
    funext z
    rw [Density.move,Density.move,dite_eq_left g,dite_eq_left g,
      Density.clip_eq _ (Density.clip g a).property]
  rw [e]
  exact P.move_preserves (Density.clip g a).property ht

theorem send_preserves (P : Density T) (h : Continuous X) (x : R3) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (send P X x t) volume volume := by
  let f (a : ℝ) (z : PhasePoint) := P.move a t (base X x a + z)
  have m : Continuous (uncurry f) :=
    P.move_cont continuous_fst continuous_const (((base_cont h x).comp continuous_fst).add continuous_snd)
  have u (a : ℝ) : MeasurePreserving (f a) volume volume :=
    (free_preserves P ht a).comp ((measurePreserving_add_left volume (base X x a).1).prod
      (measurePreserving_add_left volume (base X x a).2))
  have z : MeasurePreserving (fun p : ℝ × PhasePoint => (p.1, f p.1 p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (g:=f) m.measurable (Eventually.of_forall fun a => (u a).map_eq)
  exact z.comp (Chart.switch R3 ℝ R3)

def ticket (P : Density T) (X : ℝ → PhasePoint) (x : R3) (R p r t : ℝ) (y : R3) :=
  {l : Launch | l.1 ∈ Icc 0 T ∧ r ≤ ‖l.2‖ ∧ ‖l.2‖ ≤ R ∧ dist (child P X x l t).1 y ≤ p}

theorem child_cont (P : Density T) (h : Continuous X) (x : R3) :
    Continuous (uncurry (child P X x)) :=
  P.move_cont continuous_fst.fst continuous_snd (((base_cont h x).comp continuous_fst.fst).add
    (continuous_const.prodMk continuous_fst.snd))

theorem ticket_meas (P : Density T) (h : Continuous X) (x : R3) (R p r t : ℝ) (y : R3) :
    MeasurableSet (ticket P X x R p r t y) :=
  (measurable_fst measurableSet_Icc).inter ((measurableSet_le measurable_const measurable_snd.norm).inter
    ((measurableSet_le measurable_snd.norm measurable_const).inter
    (measurableSet_le (((child_cont P h x).comp
      (continuous_id.prodMk continuous_const)).fst.dist continuous_const).measurable measurable_const)))

end
end CoulombR12.Fork
