import CoulombR12.AmbientDetails.Jacobian

/-! Condition (T) uses only actual returns of distinct elastic velocities. Either outgoing phase on the support suffices under (S). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.AmbientDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Shooting
open ElasticRank (Input Data)
variable {a b T : ℝ} {P : Density T} {Q : Tower.First T} {x u u' : R3} {y : Data}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def elastic (Q : Tower.First T) : Prop :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x v w u u' : R3,
    (x,v) ∈ tsupport (Q.f a) → (x,w) ∈ tsupport (Q.f a) →
    v+w = u+u' → ‖v-w‖ = ‖u-u'‖ → u ≠ u' → F Q a ((x,u,u'),b) = 0 →
    2 ≤ rank (J Q a ((x,u,u'),b))

theorem jacobian (e : P.f = Q.f) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (lt : a < b)
    (x u u' : R3) : J Q a ((x,u,u'),b) = ElasticRank.linear P a b (x,u,u') :=
  matrix (y:=((x,u,u'),b)) e (ha.1.trans_lt (lt.trans_le hb.2)) ha hb

theorem elastic_iff (e : P.f = Q.f) : elastic Q ↔ ElasticRank.ConditionT P := by
  constructor
  · rintro h a ha b hb lt x v w u u' hv hw ⟨p,q⟩ ne ret
    rw [←jacobian e ha hb lt]
    rw [e] at hv hw
    apply h a ha b hb lt x v w u u' hv hw p q ne
    exact (agree e ha (show ((x,u,u'),b) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hb⟩)).trans ret
  intro h a ha b hb lt x v w u u' hv hw p q ne ret
  rw [jacobian e ha hb lt]
  rw [←e] at hv hw
  apply h a ha b hb lt x v w u u' hv hw ⟨p,q⟩ ne
  exact (agree e ha (show ((x,u,u'),b) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hb⟩)).symm.trans ret

theorem occupied (e : P.f = Q.f) (h : S Q) (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (lt : a < b)
    (m : (x,u) ∈ tsupport (Q.f a) ∨ (x,u') ∈ tsupport (Q.f a)) :
    2 ≤ rank (J Q a ((x,u,u'),b)) := by
  rw [jacobian e ha hb lt]
  rw [←e] at m
  exact ElasticRank.occupied_out P ((shooting_iff e).mp h) ha hb lt.ne' m

end
end CoulombR12.AmbientDetails
