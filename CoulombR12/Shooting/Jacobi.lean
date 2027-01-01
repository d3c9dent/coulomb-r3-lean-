import CoulombR12.Shooting.Reverse

/-! The vector Jacobi equation and time derivatives on the closed interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Shooting
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move

lemma ftc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {U V : ℝ → E} (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (c : ContinuousOn V (Icc 0 T))
    (e : ∀ b ∈ Icc 0 T, U b = U a + ∫ u in a..b, V u) :
    HasDerivWithinAt U (V t) (Icc 0 T) t := by
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have j := c.integrableOn_Icc (μ := volume)
  have m := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem j.aestronglyMeasurable
    (self_mem_nhdsWithin (s:=Icc 0 T) (a:=t))
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s:=Icc 0 T)
    (j.mono_set (uIcc_subset_Icc ha ht)).intervalIntegrable m (c t ht)).const_add
      (U a)).congr e (e t ht)

lemma move_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    HasDerivWithinAt (fun b => P.move a b z)
      ((P.move a t z).2,selfField P.f t (P.move a t z).1) (Icc 0 T) t := by
  apply ftc ha ht (P.rhs_cont a z)
  intro b hb
  rw [P.move_self ha]
  exact P.move_ode ha hb z

def change (P : Density T) (a : ℝ) (z h : PhasePoint) (u : ℝ) : PhasePoint :=
  ((dFlow P a u z h).2,P.J u (P.move a u z).1 (dFlow P a u z h).1)

lemma change_cont (P : Density T) (ha : a ∈ Icc 0 T) (z h : PhasePoint) :
    ContinuousOn (change P a z h) (Icc 0 T) := by
  have m : MapsTo (fun r => (r,(P.move a r z).1)) (Icc 0 T) (Icc 0 T ×ˢ (univ : Set R3)) :=
    fun _ ht => ⟨ht,trivial⟩
  have e := P.cj.comp (continuousOn_id.prodMk (P.curve_cont a z).fst.continuousOn) m
  have g : Continuous fun u => dFlow P a u z h :=
    dFlow_cont P (ha.1.trans ha.2) continuous_const continuous_id continuous_const continuous_const
  exact g.snd.continuousOn.prodMk (e.clm_apply g.fst.continuousOn)

lemma jacobi (P : Density T) (ha : a ∈ Icc 0 T) (hu : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (z h : PhasePoint) :
    dFlow P a t z h - dFlow P a s z h = ∫ r in s..t, change P a z h r := by
  obtain ⟨c,e⟩ := tangent P ha z
  let B := Window.canonical P
  have a₁ := rough_variational_apply ha (zero_le_one.trans (le_max_left 1 B.lip))
    (B.phaseLinear_aestronglyMeasurable (P.curve_cont a z).continuousOn)
    (fun r _ => B.phaseLinear_bound r _) c e h
  refine (a₁.2 s hu t ht).trans (intervalIntegral.integral_congr ?_)
  intro r hr
  have m := uIcc_subset_Icc hu ht hr
  simp only [change,B,RoughSpatialField.phaseLinear,Window.canonical,
    RoughFieldData.extend,ite_eq_left m]
  rfl

lemma time_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z h : PhasePoint) :
    HasDerivWithinAt (fun b => dFlow P a b z h) (change P a z h t) (Icc 0 T) t := by
  apply ftc ha ht (change_cont P ha z h)
  intro b hb
  exact (sub_eq_iff_eq_add'.mp (jacobi P ha ha hb z h))

lemma B_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (v : R3) : HasDerivWithinAt (fun b => blockB P a b z v)
      (speed P a t z v) (Icc 0 T) t := (time_deriv P ha ht z (0,v)).fst

lemma speed_deriv (P : Density T) (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (z : PhasePoint) (v : R3) : HasDerivWithinAt (fun b => speed P a b z v)
      (P.J t (P.move a t z).1 (blockB P a t z v)) (Icc 0 T) t :=
  (time_deriv P ha ht z (0,v)).snd

end
end CoulombR12.Shooting
