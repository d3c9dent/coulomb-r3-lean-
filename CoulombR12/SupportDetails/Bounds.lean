import CoulombR12.SupportDetails.Small

/-! The ordinary logarithmic bound and both elastic volume bounds with one neighbourhood, chosen before the radius, the lag and the tolerance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SupportDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open ElasticRank (pack)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {K : Set PhasePoint} {A : Seed}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def Bounds (Q : Tower.First T) : Prop :=
  ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧
    (∀ a ∈ Icc 0 T, ∀ x v w u u' : R3,
      inTube Q (r/2) a x v → scattering v w u u' → ‖v-w‖ ≤ δ →
      inTube Q r a x u ∧ inTube Q r a x u') ∧
    (∀ R d : ℝ, 0 < R → 0 < d → ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 < p →
      (tests T R d).real (ordinary Q r p) ≤ C * (p^3*(1+|Real.log p|)) ∧
      (tests T R d).real (outgoing Q r R d p) ≤ C * p^2 ∧
      (seeds T R).real (returnSet Q r R d p) ≤ C * p)

theorem three (tn : 0 ≤ T) (e : P.f = Q.f)
    (h : AmbientDetails.S Q) (l : AmbientDetails.elastic Q) : Bounds Q := by
  obtain ⟨r,rp,s,t⟩ := ElasticRank.buffer P tn
    ((AmbientDetails.shooting_iff e).mp h) ((AmbientDetails.elastic_iff e).mp l)
  have same : tube (RankTest.occupied P) r = neighborhood Q r := by
    rw [RankTest.occupied,e];rfl
  rw [same] at s t
  have closed : IsClosed (neighborhood Q r) :=
    same ▸ (compact_tube (RankTest.compact_occupied P tn) r).isClosed
  obtain ⟨δ,dp,j⟩ := slow e rp
  refine ⟨r,δ,rp,dp,j,?_⟩
  intro R d hr hd
  obtain ⟨D,dn,ordinaryBound⟩ := Secants.averaged P tn s closed R hd
  obtain ⟨A,an,squareBound⟩ := square P tn closed s t R hd
  obtain ⟨B,bn,returnBound⟩ := linear P tn closed s t hr hd
  refine ⟨D+A+B,by positivity,?_⟩
  intro p hp
  refine ⟨?_,?_,?_⟩
  · exact ((measureReal_mono (simple e r p)).trans (ordinaryBound p hp)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [an,bn]) (by unfold Secants.cost;positivity))
  · exact ((measureReal_mono (eligible e r R d p)).trans (squareBound p hp)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [dn,bn]) (by positivity))
  · exact ((measureReal_mono (exists_date e r R d p)).trans (returnBound p hp)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [dn,an]) hp.le)

end
end CoulombR12.SupportDetails
