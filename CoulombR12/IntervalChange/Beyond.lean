import CoulombR12.IntervalChange.Clock

/-! A shift beyond the critical interval followed by scaling to any positive duration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalChange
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
open Critical (dilate)
open Directional
open CoulombR3.Section4.Units (Clock scaled phase scaled_cancel)
open Escape (Margin)
open Exceptional (blockB)
open RankTest (matrix)
variable {Q : Density S} {u : ℝ → R3}
attribute [local irreducible] Density.J
set_option synthInstance.maxSize 8192

open CoulombR3.Section4.Units (third third_pos cube_third density)
open Returns (Hypotheses unitWeights)

/-- The literal infimum in the negative example. Singular values are
zero-indexed and the diagonal is not in the infimum. -/
def values (P : Density T) := {s : ℝ | ∃ a ∈ Icc 0 T, ∃ b ∈ Icc 0 T,
    a < b ∧ ∃ z : PhasePoint, s = (( (b-a)⁻¹ • blockB P a b z).toLinearMap.singularValues 1)}
def sigma₂ (P : Density T) := sInf (values P)

lemma positive (P : Density T) (ht : 0 < T) (cp : 0 < c) (h : Margin P T c) :
    0 < sigma₂ P := by
  have n : (values P).Nonempty :=
    ⟨_,0,⟨le_rfl,ht.le⟩,T,⟨ht.le,le_rfl⟩,ht,0,rfl⟩
  apply cp.trans_le (le_csInf n ?_)
  rintro _ ⟨a,i,b,j,e,z,rfl⟩
  rw [← RankTest.matrix_eq P i j e.ne']
  exact h a i b j e.le z

lemma global (P : Density T) (cp : 0 < c) (h : Margin P T c) : Secants.Global P := by
  intro a ha t ht i z
  rw [← RankTest.matrix_rank P ha ht i.ne']
  exact (Singular.positive _).mp (cp.trans_le (h a ha t ht i.le z))

def Beyond (P : Density T) :=
  constant P T < 0 ∧ 0 < sigma₂ P ∧ Hypotheses unitWeights P

theorem scaled_example (P : Density T) (ht : 0 < T) (g : Critical.Gap P)
    (n : Negative P T) (sp : 0 < S) :
    ∃ b : ℝ, 0 < b ∧ ∃ Q : Density S, Q.f 0 = density b (P.f 0) ∧ Beyond Q := by
  obtain ⟨s,a,i,k,c,p,m⟩ := Escape.cross P ht g n
  let b := third (s/S)
  have j := div_pos a sp
  have bp : 0 < b := third_pos j
  have h : Clock b s S := ⟨bp,a,by rw [show b = _ from rfl,cube_third j,
    div_mul_cancel₀ _ sp.ne']⟩
  let Q := Units.rescale (P.shorten i) h
  have e : Q.f = scaled b (P.shorten i).f := rfl
  have u := transport h e (on_prefix P i m)
  refine ⟨b,bp,Q,?_,?_,positive Q sp p u,Secants.unit_global Q sp.le (global Q p u)⟩
  · rw [e,scaled,mul_zero];rfl
  · rw [quotient h e]
    unfold constant quotients action value Directional.m Density.J at k ⊢
    exact k

end
end CoulombR12.IntervalChange
