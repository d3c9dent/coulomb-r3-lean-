import CoulombR12.Statement.Flow
import CoulombR12.ElasticRank.Derivative

/-! The shooting block as the actual velocity derivative, on exactly the support in condition (S). -/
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

def B (Q : Tower.First T) (a b : ℝ) (x v : R3) : R3 →L[ℝ] R3 :=
  fderiv ℝ (fun w => (phase Q a b (x,w)).1) v

def S (Q : Tower.First T) : Prop :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a < b → ∀ x v : R3,
    (x,v) ∈ tsupport (Q.f a) → 2 ≤ rank (B Q a b x v)

theorem block (e : P.f = Q.f) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (x v : R3) :
    B Q a b x v = Exceptional.blockB P a b (x,v) := by
  have h : HasFDerivAt (fun w : R3 => (x,w)) (ContinuousLinearMap.inr ℝ R3 R3) v :=
    (hasFDerivAt_const (𝕜:=ℝ) x v).prodMk (hasFDerivAt_id v)
  unfold B
  rw [phase_eq Q P e ha hb]
  exact ((Exceptional.dPos_deriv P ha hb (x,v)).comp v h).fderiv

theorem shooting_iff (e : P.f = Q.f) : S Q ↔ RankTest.S P := by
  constructor
  · rintro h a ha b hb lt ⟨x,v⟩ z
    rw [←block e ha hb]
    rw [e] at z
    exact h a ha b hb lt x v z
  intro h a ha b hb lt x v z
  rw [block e ha hb]
  rw [←e] at z
  exact h a ha b hb lt _ z

end
end CoulombR12.AmbientDetails
