import CoulombR12.CycleBox.Support
import CoulombR12.Returns.Negative
import CoulombR3.Section2.RoughShortHardFlow

/-! Signed comparison trajectories, also for a prescribed common integrable acceleration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleLocal
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns
open CoulombR3.Section2.Background
open scoped Interval
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}

def orbit (P : Density T) (H : Force T) : Motion :=
  fun t => if t < 0 then Background.shear t else H.go P 0 t

lemma direct (P : Density T) (H : Force T) (ht : 0 ≤ t) :
    orbit P H t = H.go P 0 t := ite_eq_right ht.not_gt

lemma drift (P : Density T) (H : Force T) (ht : t < 0) :
    orbit P H t = Background.shear t := ite_eq_left ht

lemma orbit_m (P : Density T) (H : Force T) : Measurable (uncurry (orbit P H)) := by
  let U := {z : ℝ × PhasePoint | z.1 < 0}
  have h : MeasurableSet U := measurableSet_lt measurable_fst measurable_const
  let w := fun z : ℝ × PhasePoint => Background.shear z.1 z.2
  have a : Measurable w := by unfold w Background.shear; fun_prop
  let f := fun z : ℝ × PhasePoint => H.go P 0 z.1 z.2
  have b : Measurable f := (H.continuous_go P continuous_const continuous_fst continuous_snd).measurable
  rw [show uncurry (orbit P H) = U.piecewise w f by
    funext z; by_cases l : z.1 < 0 <;> simp [uncurry,orbit,l,piecewise,U,w,f] ]
  exact a.piecewise h b

lemma orbit_vol (P : Density T) (H : Force T) (ht : t ≤ T) :
    MeasurePreserving (orbit P H t) volume volume := by
  rcases lt_or_ge t 0 with a|a
  · rw [drift P H a]
    exact shear_volume _
  rw [direct P H a]
  exact H.preserves P (left_mem_Icc.mpr (a.trans ht)) ⟨a,ht⟩

def extForce (H : Force T) := (Icc (0:ℝ) T).indicator H.g

lemma extInt (H : Force T) : IntegrableOn (extForce H) (Icc (-a) T) :=
  (H.int.integrable_indicator measurableSet_Icc).integrableOn

lemma zero_mem (F : FlowData a T) : 0 ∈ Icc (-a) T :=
  ⟨neg_nonpos.mpr F.ha.le,F.origin.2⟩

def run (F : FlowData a T) (H : Force T) :=
  (Window.canonical F.toDensity).flow (zero_mem F) (extInt H)

lemma positive (F : FlowData a T) (H : Force T) (h : t ∈ Icc 0 T) (z : PhasePoint) :
    (run F H).atPhase z t = H.go F.toDensity 0 t z := by
  let B := Window.canonical F.toDensity
  let U := run F H
  have sub : Icc 0 T ⊆ Icc (-a) T := Icc_subset_Icc (zero_mem F).1 le_rfl
  have e (x : PhasePoint) (t : ℝ) (ht : t ∈ Icc 0 T) :
      U.atPhase x t = x + ∫ r in (0:ℝ)..t, B.phase H.g r (U.atPhase x r) := by
    refine (U.equation x t (sub ht)).trans (congrArg (x + ·) ?_)
    exact intervalIntegral.integral_congr fun r hr => by
      simp only [B,RoughSpatialField.phase,extForce,indicator_of_mem (uIcc_subset_Icc F.origin ht hr)]
  let L : RoughIntegralFlow 0 T 0 (B.phase H.g) :=
    ⟨U.atPhase,fun x => (U.continuousOn x).mono sub,e⟩
  have v := L.restart (B.flow F.origin H.int) F.origin F.origin
    (zero_le_one.trans (le_max_left (1:ℝ) B.lip))
    (fun _ c => B.phase_integrable H.int c) (fun t _ => B.phase_lipschitz H.g t) z h
  rw [L.initial F.origin] at v
  exact v.symm.trans (H.go_eq _ F.origin h z).symm

end
end CoulombR12.CycleLocal
