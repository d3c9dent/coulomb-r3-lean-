import CoulombR12.AmbientDetails.Block
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! The ambient linear map acts on all three position coordinates, both independent outgoing velocities and time. Uniqueness also holds at either time endpoint. -/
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

def F (Q : Tower.First T) (a : ℝ) (z : Data) : R3 :=
  (phase Q a z.2 (z.1.1,z.1.2.1)).1 - (phase Q a z.2 (z.1.1,z.1.2.2)).1

def J (Q : Tower.First T) (a : ℝ) (z : Data) : Data →L[ℝ] R3 :=
  fderivWithin ℝ (F Q a) (univ ×ˢ Icc 0 T) z

theorem agree (e : P.f = Q.f) (ha : a ∈ Icc 0 T) :
    EqOn (F Q a) (fun z => ElasticRank.F P (a,z)) (univ ×ˢ Icc 0 T) := by
  intro z hz
  unfold F
  rw [phase_eq Q P e ha hz.2]
  rfl

theorem joint (e : P.f = Q.f) (ha : a ∈ Icc 0 T) (hy : y.2 ∈ Icc 0 T) :
    HasFDerivWithinAt (F Q a) (ElasticRank.J P (a,y)) (univ ×ˢ Icc 0 T) y :=
  (ElasticRank.derivative P a ha y ⟨mem_univ _,hy⟩).congr (agree e ha)
    (agree e ha (show y ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hy⟩))

theorem unique (tp : 0 < T) (hy : y.2 ∈ Icc 0 T) :
    UniqueDiffWithinAt ℝ (univ ×ˢ Icc 0 T) y :=
  (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc tp)) y ⟨mem_univ _,hy⟩

theorem matrix (e : P.f = Q.f) (tp : 0 < T) (ha : a ∈ Icc 0 T) (hy : y.2 ∈ Icc 0 T) :
    J Q a y = ElasticRank.linear P a y.2 y.1 := (joint e ha hy).fderivWithin (unique tp hy)

end
end CoulombR12.AmbientDetails
