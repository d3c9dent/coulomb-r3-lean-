import CoulombR12.DirichletDetails.Quotient
import CoulombR12.AmbientDetails.Elastic
import CoulombR12.AmbientDetails.Extension
import CoulombR12.DirectionalTheorem

/-! Least and largest singular values and the proper global inverse for the supplied classical flow. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.EndpointDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open DirichletDetails (c)
open AmbientDetails (B)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def X (Q : Tower.First T) (a b : ℝ) (x v : R3) : R3 := (phase Q a b (x,v)).1

theorem X_eq (e : P.f = Q.f) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x : R3) :
    X Q a b x = Variation.X P a b x := by
  funext v
  rw [X,phase_eq Q P e ha hb]
  rfl

theorem nonneg (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q) :
    Directional.Nonnegative P T :=
  (Directional.nonnegative_iff P tn le_rfl).mp (by rwa [←DirichletDetails.constant_eq tn e])

theorem least (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q) (hd : 0 < d) :
    ∃ l : ℝ, 0 < l ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x v w : R3, l * (T-|b-a|) * ‖w‖ ≤ ‖B Q a b x v w‖ := by
  have ps := Variation.scale_pos P d tn
  refine ⟨(Variation.scale P d)⁻¹,inv_pos.mpr ps,?_⟩
  intro a ha b hb h x v w
  rw [AmbientDetails.block e ha hb,mul_assoc,inv_mul_le_iff₀ ps]
  exact Variation.least ha hb le_rfl (nonneg tn e q) hd h (x,v) w

theorem largest (tn : 0 ≤ T) (e : P.f = Q.f) (q : 0 ≤ c Q) (R : ℝ) (hd : 0 < d) :
    ∃ l : ℝ, 0 < l ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
      ∀ x v : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → l ≤ ‖B Q a b x v‖ := by
  obtain ⟨l,lp,k⟩ := Endpoint.largest (nonneg tn e q) tn R hd
  refine ⟨l,lp,?_⟩
  intro a ha b hb h x v hx hv
  rw [AmbientDetails.block e ha hb]
  exact k a ha b hb h x v hx hv

theorem bijective (e : P.f = Q.f) (q : 0 ≤ c Q) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (ne : b ≠ a) (lt : |b-a| < T) (x : R3) :
    IsProperMap (X Q a b x) ∧ Bijective (X Q a b x) := by
  rw [X_eq e ha hb]
  exact Variation.proper_inverse ha hb le_rfl (nonneg (ha.1.trans ha.2) e q) ne lt x

end
end CoulombR12.EndpointDetails
