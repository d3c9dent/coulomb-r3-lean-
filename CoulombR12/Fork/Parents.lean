import CoulombR12.Fork.Track
import CoulombR12.Exceptional.External

/-! Provide the parent variation certificate directly from the prescribed external impulse. Only an L¹ bound is used. -/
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

variable {e : Launch × Launch} {U : Set (Launch × Launch)}


open Exceptional.Application
attribute [local irreducible] Force.go

def spend (P : Density T) (H : Force T) (s : ℝ) := P.M*s + ∫ t in (0:ℝ)..s, ‖H.g t‖

lemma spend_mem (P : Density T) (H : Force T) (hs : s ∈ Icc 0 T) :
    spend P H s ∈ Icc 0 (P.M*T+H.cost) := by
  unfold spend
  rw [intervalIntegral.integral_of_le hs.1]
  refine ⟨add_nonneg (mul_nonneg P.m_nonneg hs.1) (integral_nonneg fun _ => norm_nonneg _),
    add_le_add (mul_le_mul_of_nonneg_left hs.2 P.m_nonneg) ?_⟩
  exact setIntegral_mono_set H.int.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)).eventuallySubset

lemma spend_monotone (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T)
    (z : PhasePoint) (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (e : s ≤ t) :
    dist (H.go P a t z).2 (H.go P a s z).2 ≤ spend P H t - spend P H s := by
  have hz : 0 ∈ Icc 0 T := left_mem_Icc.mpr (hs.1.trans hs.2)
  have hn : IntegrableOn (fun t => ‖H.g t‖) (Icc 0 T) := H.int.norm
  have v := uIcc_subset_Icc hs ht
  have c : Continuous (fun u => H.go P a u z) :=
    H.continuous_go P continuous_const continuous_id continuous_const
  rw [dist_eq_norm,go_vel P H ha hs ht,intervalIntegral.integral_add
    ((ca P c.continuousOn v).intervalIntegrable) (H.int.mono_set v).intervalIntegrable,
    spend,spend,add_sub_add_comm,intervalIntegral.integral_interval_sub_left
      (hn.mono_set (uIcc_subset_Icc hz ht)).intervalIntegrable
      (hn.mono_set (uIcc_subset_Icc hz hs)).intervalIntegrable,←mul_sub]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← abs_of_nonneg (sub_nonneg.mpr e)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      fun u hu => P.be u (v (uIoc_subset_uIcc hu)) _
  exact intervalIntegral.norm_integral_le_integral_norm e

theorem parent_of_forced (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T)
    (z : PhasePoint) (d : P.M*T+H.cost ≤ D)
    (v : ∀ t ∈ Icc 0 T, ‖(H.go P a t z).2‖ ≤ D) :
    Parent T D (fun t => H.go P a t z) := by
  refine ⟨(add_nonneg (mul_nonneg P.m_nonneg (ha.1.trans ha.2)) H.cost_nn).trans d,
    H.continuous_go P continuous_const continuous_id continuous_const,v,
    fun _ hs _ ht => H.pos_step P ha hs ht z,spend P H,?_⟩
  intro s hs
  have h := spend_mem P H hs
  exact ⟨⟨h.1,h.2.trans d⟩,fun t ht st => spend_monotone P H ha z hs ht st⟩


end
end CoulombR12.Fork
