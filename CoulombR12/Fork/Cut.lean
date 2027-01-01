import CoulombR12.Fork.Shift
import CoulombR3.Section2.RoughBadTime

/-! Embedding an ordinary translation in the ATG two-leg variational equation with a zero first leg. -/
open Set MeasureTheory Filter Function Metric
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

abbrev Leg (P : Density T) := RoughActualCut (Window.canonical P) 0 T

def cut (P : Density T) (X : ℝ → PhasePoint) (x : R3) (ha : a ∈ Icc 0 T) : Leg P :=
  ⟨a,ha,base X x a,a,ha,0,fun _ => 0,integrableOn_zero,
    fun _ => 0,integrableOn_zero,0,fun _ => 0,integrableOn_zero⟩

theorem cut_eq (P : Density T) (X : ℝ → PhasePoint) (x : R3)
    (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (v : R3) :
    (cut P X x ha).parent v t = child P X x (a,v) t := by
  have e : (cut P X x ha).bridgePhase v = base X x a + (0,v) := by
    change ((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).atPhase
      ((base X x a).1,(base X x a).2+v) a + 0 = _
    rw [((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).initial ha,add_zero]
    exact Prod.ext (add_zero _).symm rfl
  unfold RoughActualCut.parent
  rw [e]
  exact (P.move_eq ha ht _).symm

def critical (k : Leg P) (δ : ℝ) :=
  {p : ℝ × R3 | p.1 ∈ Icc 0 T ∧ ∃ x : R3, x ≠ 0 ∧
        ‖fderiv ℝ (fun v => (k.parent v p.1).1) p.2 x‖ ≤ δ * ‖x‖}

theorem critical_meas (k : Leg P) (δ : ℝ) :
    MeasurableSet (critical k δ) := k.badTime_measurable δ

def BadLength (P : Density T) (C : ℝ) :=
  ∀ (k : Leg P) (δ : ℝ), 0 ≤ δ → ∀ (μ : Measure R3) [SFinite μ],
    (volume.prod μ) (critical k δ) ≤ ENNReal.ofReal (C*δ) * μ univ

theorem bad_length (P : Density T) (tn : 0 ≤ T) : ∃ C, 0 < C ∧ BadLength P C := by
  obtain ⟨C,c,h⟩ := rough_actual_bad_time_fiber (B:=Window.canonical P)
    (left_mem_Icc.mpr tn) (fun t _ => Local.canonical_sym P t)
  refine ⟨C,c,fun k δ z μ _ => h k z μ ?_ ?_⟩
  · simp
  intro u t ht
  have hD : ContinuousAt (k.parent u) t :=
    (((Window.canonical P).flow k.bridgeTime_mem k.bridgeForce_int).continuousOn
      (k.bridgePhase u)).continuousAt (mem_interior_iff_mem_nhds.mp ht)
  have m : ContinuousAt (fun r => (r,(k.parent u r).1)) t :=
    continuousAt_id.prodMk_nhds hD.fst
  have n := mem_interior_iff_mem_nhds.mp ht
  have d : ContinuousAt (uncurry P.J) (t,(k.parent u t).1) :=
    P.cj.continuousAt (prod_mem_nhds n univ_mem)
  apply (d.comp (f:=fun r => (r,(k.parent u r).1)) m).congr
  filter_upwards [n] with r e
  simp [Window.canonical,RoughFieldData.extend,e,uncurry]

end
end CoulombR12.Fork
