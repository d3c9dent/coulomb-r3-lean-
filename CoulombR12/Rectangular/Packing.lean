import CoulombR12.Rectangular.Overlap

/-! Shared velocities with a uniform bound on all candidate target pieces. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {D : ℝ} {l : Launch} {Z : ℝ → R3} {I J : Set ℝ} {S₀ : Set R3}
  {K : Set PhasePoint} {Y Y' : Piece} {j j' u₁ u₂ : R3} {e : Site}

lemma enlarged (P : Density T) (R D : ℝ) :
    ∃ L : ℝ, Limits P R D L ∧ P.M ≤ L := by
  obtain ⟨U,m⟩ := limits_exist P R D
  have j : U ≤ max U P.M := le_max_left ..
  exact ⟨max U P.M,⟨m.flow.trans j,m.size.trans j,m.jump.trans j,
    m.block.trans j,m.variation.trans j,m.matchV.trans j⟩,le_max_right ..⟩

/-- Even a pointwise restriction to the comparison flight suffices, with
only an upper bound on the local two-flight integral. -/
theorem broad (P : Density T) (tn : 0 ≤ T) (R d : ℝ) (dn : 0 ≤ D) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, p ≤ d/2 →
    ∀ K : Set PhasePoint, IsClosed K → ∀ J : Set ℝ, IsClosed J → Short P J →
    ∀ l : Launch, l.1 ∈ Icc 0 T →
    localDensity P K R (d/2) (radius P R D p) l ≤ p^(1.98:ℝ) →
    let U := Prod.mk l ⁻¹' crowd P K R d D p J
    volume U ≠ ⊤ ∧ volume.real U ≤ packConstant R * p^(1.07995:ℝ) := by
  obtain ⟨L,lim,bound⟩ := enlarged P R D
  have ln := (growth_pos _).le.trans lim.flow
  have m := scale_small (by norm_num : (0.42:ℝ) < 0.43) (4*cap P R D) zero_lt_one
  have tiny := small_u R (overlapCost L) (overlapCost_nn ln)
  filter_upwards [tiny,align L ln,m,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p b al small hp pu hd K k J j sh l hl low
  have pp : 0 < p := hp
  have pu : p < 1 := pu
  let U := Prod.mk l ⁻¹' crowd P K R d D p J
  have i (u : U) : ∃ Y ∈ pieces D, p^(0.000025:ℝ) ≤
      (velocities R).real (hits P K R d D p J (l,u.val) Y) := u.property.2.2
  choose Y y m using i
  let S (u : U) := hits P K R d D p J (l,u.val) (Y u)
  refine b U S ?_ m ?_
  · intro u
    exact (hits_closed P tn k R d D p j (continuous_const (y:=(l,u.val)))
      (continuous_const (y:=Y u)) continuous_id).measurableSet
  intro u v e
  rw [one_mul] at small
  exact intersection lim al bound small.le dn k.measurableSet hl sh pp pu.le hd (y u) (y v)
    u.property.2.1 v.property.2.1 low e (Subset.refl _)

end
end CoulombR12.Rectangular
