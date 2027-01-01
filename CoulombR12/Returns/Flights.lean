import CoulombR12.Classical.Window
import CoulombR3.Section2.RoughCutParameters

/-! The two-time characteristic on an arbitrary classical interval.
The first time is the launch time. The second time is the observation time.
Only values inside the interval enter the return condition. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

variable {T s t u : ℝ}

namespace Density
open Window

def clip (h : 0 ≤ T) (s : ℝ) : Icc 0 T :=
  ⟨max 0 (min T s),le_max_left ..,max_le h (min_le_left ..)⟩

theorem clip_eq (h : 0 ≤ T) (hs : s ∈ Icc 0 T) : clip h s = ⟨s,hs⟩ :=
  Subtype.ext (by simp only [clip,min_eq_right hs.2,max_eq_right hs.1])

theorem clip_cont (h : 0 ≤ T) : Continuous (clip h) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

def move (P : Density T) (s t : ℝ) (z : PhasePoint) : PhasePoint :=
  if h : 0 ≤ T then (canonical P).transport (g:=fun _ => 0) integrableOn_zero
    (clip h s) z (clip h t) else z

variable (P : Density T)

theorem move_eq (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    P.move s t z = (trajectories P hs).atPhase z t := by
  rw [move,dite_eq_left (hs.1.trans hs.2),clip_eq _ hs,clip_eq _ ht]
  rfl

theorem move_cont {X : Type*} [TopologicalSpace X] {a b : X → ℝ} {z : X → PhasePoint}
    (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    Continuous fun x => P.move (a x) (b x) (z x) := by
  by_cases h : 0 ≤ T
  · let arg (x : X) : Icc 0 T × PhasePoint × Icc 0 T :=
      (clip h (a x),z x,clip h (b x))
    have c : Continuous arg :=
      ((clip_cont h).comp ha).prodMk (hz.prodMk ((clip_cont h).comp hb))
    let f (p : Icc 0 T × PhasePoint × Icc 0 T) :=
      (canonical P).transport (g:=fun _ => 0) integrableOn_zero p.1 p.2.1 p.2.2
    have hf : Continuous f := (canonical P).continuous_transport (g:=fun _ => 0) integrableOn_zero
    have he : (fun x => P.move (a x) (b x) (z x)) = f ∘ arg := by
      funext x
      rw [move,dite_eq_left h]
      rfl
    rw [he]
    exact hf.comp c
  · simp only [move,dite_eq_right h]
    exact hz

theorem move_self (hs : s ∈ Icc 0 T) (z : PhasePoint) : P.move s s z = z := by
  rw [P.move_eq hs hs,(trajectories P hs).initial hs]

theorem move_comp (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (hu : u ∈ Icc 0 T) (z : PhasePoint) : P.move t u (P.move s t z) = P.move s u z := by
  rw [P.move_eq hs ht,P.move_eq ht hu,P.move_eq hs hu]
  exact (canonical P).flow_restart hs ht hu (g:=fun _ => 0) integrableOn_zero z

theorem inverse_move (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    LeftInverse (P.move t s) (P.move s t) :=
  fun z => (P.move_comp hs ht hs z).trans (P.move_self hs z)

theorem move_preserves (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    MeasurePreserving (P.move s t) volume volume := by
  rw [show P.move s t = fun z => (trajectories P hs).atPhase z t from funext (P.move_eq hs ht)]
  exact preserves P hs ht

theorem move_conserves (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    P.f t (P.move s t z) = P.f s z := by
  rw [P.move_eq hs ht]
  exact along P hs z ht

theorem move_ode (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    P.move s t z = z + ∫ r in s..t, ((P.move s r z).2,selfField P.f r (P.move s r z).1) := by
  rw [P.move_eq hs ht,(trajectories P hs).equation z t ht]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [P.move_eq hs (uIcc_subset_Icc hs ht hr)]
  rfl

theorem move_lipschitz (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    LipschitzWith ⟨Real.exp (max 1 P.M * T),Real.exp_nonneg _⟩ (P.move s t) := by
  have g := (canonical P).flow_uniform_lip hs ht (g:=fun _ => 0) integrableOn_zero
  rw [sub_zero] at g
  rw [show P.move s t = fun z => (trajectories P hs).atPhase z t from funext (P.move_eq hs ht)]
  exact g

end Density

namespace Returns

abbrev Launch := ℝ × R3
abbrev Observation := Launch × ℝ

/-- Phase at time zero of a velocity launched at the spacetime point l. -/
def pre (P : Density T) (l : Launch) (v : R3) := P.move l.1 0 (l.2,v)
def pos (P : Density T) (q : Observation) (v : R3) := (P.move q.1.1 q.2 (q.1.2,v)).1

variable (P : Density T)
theorem pre_cont {X : Type*} [TopologicalSpace X] {l : X → Launch} {v : X → R3}
    (hl : Continuous l) (hv : Continuous v) : Continuous fun x => pre P (l x) (v x) :=
  P.move_cont hl.fst continuous_const (hl.snd.prodMk hv)

theorem pos_cont {X : Type*} [TopologicalSpace X] {q : X → Observation} {v : X → R3}
    (hq : Continuous q) (hv : Continuous v) : Continuous fun x => pos P (q x) (v x) :=
  (P.move_cont hq.fst.fst hq.snd (hq.fst.snd.prodMk hv)).fst

theorem from_pre {q : Observation} (hs : q.1.1 ∈ Icc 0 T) (ht : q.2 ∈ Icc 0 T) (v : R3) :
    (P.move 0 q.2 (pre P q.1 v)).1 = pos P q v :=
  congrArg Prod.fst (P.move_comp hs (left_mem_Icc.mpr (hs.1.trans hs.2)) ht (q.1.2,v))

end Returns
end
end CoulombR12
