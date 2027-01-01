import CoulombR12.ShortPaths.Guard

/-! Borel events for internal and endpoint edges, including the zero-duration prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShortPaths
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Fan
open scoped Initial
variable {B : IntervalBackground} {s b N K D L R : ℝ} {J : Set ℝ} {k : ℕ}
    {X Y Z : ℝ → PhasePoint} {ι : Type} {Q : ι → ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} [MeasurableSpace Ω] {f g : Ω → ℝ → PhasePoint}

structure Family (s : ℝ) (f : Ω → ℝ → PhasePoint) : Prop where
  joint : Measurable (fun p : Ω × ℝ => f p.1 p.2)
  cont : ∀ z, ContinuousOn (f z) (Icc 0 s)

theorem Family.slice (h : Family s f) (t : ℝ) :
    Measurable fun z => f z t :=
  h.joint.comp (measurable_id.prodMk measurable_const)

theorem Family.guard (h : Family s f) (sn : 0 ≤ s) :
    MeasurableSet {ω | guardSpeed s R (f ω)} := by
  have a := measurableSet_exists_strict_prefix_hit (score:=fun z t => -‖(f z t).2‖)
    (c:= -R) sn (fun t => (h.slice t).snd.norm.neg) (fun z => (h.cont z).snd.norm.neg)
  have eq : {ω | guardSpeed s R (f ω)} =
      {ω | ∃ t ∈ Icc 0 s, -‖(f ω t).2‖ < -R}ᶜ := by
    ext z
    simp [guardSpeed]
  rw [eq]
  exact a.compl

theorem both [Fintype ι] (a : Family s f) (d : Family s g) (sn : 0 ≤ s) :
    MeasurableSet {z | met s b R (f z) (g z)} ∧
    MeasurableSet {z | light B s b R Q (f z) (g z)} := by
  have u : MeasurableSet {z | met s b R (f z) (g z)} :=
    (a.guard sn).inter ((d.guard sn).inter (hit_meas sn a.slice d.slice a.cont d.cont))
  refine ⟨u,u.inter (s₂:={z | ∀ i, atom B s b R (Q i) (f z) (g z) < ENNReal.ofReal ((b^2)⁻¹)}) ?_⟩
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have m := fan_WTest_measurable (Icc 0 s) (FanDetails.C₃ B R) (b/Q i) (Q i)
    (X:=fun z t => (f z t).1) (V:=fun z t => (f z t).2)
    (Y:=fun z t => (g z t).1) (U:=fun z t => (g z t).2)
    a.joint.fst a.joint.snd d.joint.fst d.joint.snd
  exact measurableSet_lt m measurable_const

end
end CoulombR12.ShortPaths
