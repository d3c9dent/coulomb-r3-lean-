import CoulombR12.Variation.Both

/-! Global invertibility for any flight of strictly subcritical length. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Variation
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
open Returns (growth growth_pos growth_one)
open Directional
variable {u f g h i j : ℝ → R3}
attribute [local irreducible] m

open Exceptional (blockB)
open Shooting (speed rank)

lemma derivative (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x v : R3) :
    HasFDerivAt (X P a b x) (blockB P a b (x,v)) v := by
  have h : HasFDerivAt (fun u : R3 => (x,u)) (ContinuousLinearMap.inr ℝ R3 R3) v :=
    (hasFDerivAt_const (𝕜:=ℝ) x v).prodMk (hasFDerivAt_id v)
  exact (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp v
    ((Exceptional.dFlow_deriv P ha hb (x,v)).comp v h)

lemma cont_block (P : Density T) (h : 0 ≤ T)
    {Y : Type*} [TopologicalSpace Y] {a b : Y → ℝ} {z : Y → PhasePoint}
    (ha : Continuous a) (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun y => blockB P (a y) (b y) (z y)) := by
  apply continuous_clm_apply.mpr
  intro w
  exact Exceptional.blockB_cont P h ha hb hz continuous_const

lemma strict_deriv (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x v : R3) :
    HasStrictFDerivAt (X P a b x) (blockB P a b (x,v)) v := by
  have c : Continuous (fun w => blockB P a b (x,w)) :=
    cont_block P (ha.1.trans ha.2) continuous_const continuous_const
      (continuous_const.prodMk continuous_id)
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall (derivative P ha hb x)) c.continuousAt

lemma lipschitz (P : Density T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x : R3) :
    LipschitzWith ⟨growth P,(growth_pos P).le⟩ (X P a b x) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  have h := Exceptional.move_bound P ha hb (x,v) (x,w)
  rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at h
  exact (le_max_left ..).trans h

theorem proper_inverse (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (sT : S ≤ T)
    (q : Nonnegative P S) (ne : b ≠ a) (Δ : |b-a| < S) (x : R3) :
    IsProperMap (X P a b x) ∧ Bijective (X P a b x) := by
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right sT
  have t := (ha.1.trans ha.2).trans sT
  have e := sub_pos.mpr Δ
  have c := positive P |b-a| t
  have g : AntilipschitzWith ⟨constantD P |b-a|/(S-|b-a|),(div_pos c e).le⟩ (X P a b x) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro v w
    change _ ≤ constantD P |b-a|/(S-|b-a|) * _
    rw [div_mul_eq_mul_div,le_div_iff₀ e,mul_comm]
    exact two_sided ha hb sT q (abs_pos.mpr (sub_ne_zero.mpr ne)) le_rfl x v w
  have f := g.isClosedEmbedding (lipschitz P (i ha) (i hb) x).uniformContinuous
  have op : IsOpenMap (X P a b x) := by
    apply isOpenMap_iff_nhds_le.mpr
    intro v
    have j := onto (regular ha hb sT q ne Δ (x,v))
    exact ((strict_deriv P (i ha) (i hb) x v).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.mpr j)).ge
  have r : IsClopen (range (X P a b x)) := ⟨f.isClosed_range,op.isOpen_range⟩
  exact ⟨f.isProperMap,g.injective,range_eq_univ.mp (r.eq_univ (range_nonempty _))⟩

end
end CoulombR12.Variation
