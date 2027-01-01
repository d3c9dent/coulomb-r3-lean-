import CoulombR12.Directional.Joint

/-! The Dirichlet test space via L² velocities and their continuous primitives. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Directional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000

variable {u v₀ v₁ : ℝ → R3}
attribute [local irreducible] m

/-- A representative of a one-dimensional H¹ curve with left trace zero.
The argument is its weak derivative, in L². -/
def path (u : ℝ → R3) (t : ℝ) := ∫ r in (0:ℝ)..t, u r

@[simp] lemma origin (u : ℝ → R3) : path u 0 = 0 := by simp [path]

structure Square (u : ℝ → R3) (a b : ℝ) : Prop where
  int : IntervalIntegrable u volume a b
  sq : IntervalIntegrable (fun t => ‖u t‖^2) volume a b

/-- H¹₀([0,S]) in the absolutely continuous representative. -/
structure Trial (u : ℝ → R3) (S : ℝ) : Prop extends Square u 0 S where
  trace : path u S = 0

theorem square_iff (h : a ≤ b) :
    Square u a b ↔ MemLp u 2 (volume.restrict (Icc a b)) := by
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  constructor
  · rintro ⟨i,j⟩
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h] at i j
    exact (memLp_two_iff_integrable_sq_norm i.aestronglyMeasurable).mpr j
  intro m
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (m.integrable (by norm_num)),
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr ?_⟩
  exact (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable).mp m

theorem trial_iff (h : 0 ≤ S) :
    Trial u S ↔ MemLp u 2 (volume.restrict (Icc 0 S)) ∧ (∫ t in (0:ℝ)..S, u t) = 0 :=
  ⟨fun q => ⟨(square_iff h).mp q.toSquare,q.trace⟩,fun e => ⟨(square_iff h).mpr e.1,e.2⟩⟩

lemma Square.cont (h : Square u 0 S) (hs : 0 ≤ S) : ContinuousOn (path u) (Icc 0 S) := by
  have c := intervalIntegral.continuousOn_primitive_interval' h.int left_mem_uIcc
  rw [uIcc_of_le hs] at c
  exact c

lemma Square.restrict (h : Square u a b) (i : a ≤ s) (j : s ≤ t) (k : t ≤ b) : Square u s t := by
  have q : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le j,uIcc_of_le (i.trans (j.trans k))]
    exact Icc_subset_Icc i k
  exact ⟨h.int.mono_set q,h.sq.mono_set q⟩

lemma Square.join (h : Square u a b) (k : Square u b c) :
    Square u a c := ⟨h.int.trans k.int,h.sq.trans k.sq⟩

lemma Square.of_cont (h : ContinuousOn u (uIcc a b)) : Square u a b :=
  ⟨h.intervalIntegrable,(h.norm.pow 2).intervalIntegrable⟩

def kinetic (u : ℝ → R3) (S : ℝ) := ∫ t in (0:ℝ)..S, ‖u t‖^2

def value (P : Density T) (u : ℝ → R3) (t : ℝ) :=
  ‖u t‖^2 + m P t (path u t)

def action (P : Density T) (u : ℝ → R3) (S : ℝ) := ∫ t in (0:ℝ)..S, value P u t

theorem kinetic_nn (u : ℝ → R3) (hs : 0 ≤ S) : 0 ≤ kinetic u S :=
  intervalIntegral.integral_nonneg hs (fun _ _ => sq_nonneg _)

theorem Square.potential (h : Square u 0 S) (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    IntervalIntegrable (fun t => m P t (path u t)) volume 0 S :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr
    ((along P continuousOn_id (h.cont hs) (Icc_subset_Icc_right i)).integrableOn_compact isCompact_Icc)

theorem Square.integrable (h : Square u 0 S) (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    IntervalIntegrable (value P u) volume 0 S := h.sq.add (h.potential P hs i)

theorem action_eq (h : Square u 0 S) (P : Density T) (hs : 0 ≤ S) (i : S ≤ T) :
    action P u S = kinetic u S + ∫ t in (0:ℝ)..S, m P t (path u t) :=
  intervalIntegral.integral_add h.sq (h.potential P hs i)

end
end CoulombR12.Directional
