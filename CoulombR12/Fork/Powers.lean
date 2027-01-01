import CoulombR12.Fork.Trim

/-! Collect the two independent density losses and the time occupation denominator before choosing the power. -/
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


def first (T R : ℝ) := 2 * (T*(257*unitBallVolumeR3)) * mass T R
def second (P : Density T) (C D R : ℝ) := density P D R * widen P D R * C * 2 * size R * T
def third (P : Density T) (D R : ℝ) := price (remainder P) R * (widen P D R)^3 * (T*(T*size R)) * T

def constant (P : Density T) (C D R : ℝ) := 1 + first T R + second P C D R + third P D R

lemma positives (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (dn : 0 ≤ D) (rn : 0 ≤ R) :
    0 ≤ first T R ∧ 0 ≤ second P C D R ∧ 0 ≤ third P D R := by
  have := price_nn (remainder_nn P tn) rn
  have := density_nn P dn rn tn
  have := size_nn rn
  have := widen_pos P tn dn rn
  have := unitBallVolumeR3_nonneg
  unfold first second third mass
  exact ⟨by positivity,by positivity,by positivity⟩

lemma constant_pos (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (dn : 0 ≤ D) (rn : 0 ≤ R) :
    0 < constant P C D R := by
  obtain ⟨_,_,_⟩ := positives P tn cn dn rn
  unfold constant
  positivity

lemma accounting (P : Density T) (C D R : ℝ) (rp : 0 < r) :
    bill T R r + r⁻¹*r⁻¹*total P C D R (r^100) r (r^10) =
      first T R*r^2 + second P C D R*r^6 + third P D R*r^138 := by
  unfold first second third bill total sumCost
  field_simp
  ring

theorem powers (P : Density T) (tn : 0 ≤ T) (cn : 0 ≤ C) (dn : 0 ≤ D) (rn : 0 ≤ R)
    (rp : 0 < r) (ru : r ≤ 1) :
    bill T R r + r⁻¹*r⁻¹*total P C D R (r^100) r (r^10) ≤ constant P C D R*r := by
  obtain ⟨i,j,k⟩ := positives P tn cn dn rn
  rw [accounting P C D R rp]
  have u : ∀ n : ℕ, 1 ≤ n → r^n ≤ r := by
    intro n h
    simpa using pow_le_pow_of_le_one rp.le ru h
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (u 2 (by decide)) i)
    (mul_le_mul_of_nonneg_left (u 6 (by decide)) j))
    (mul_le_mul_of_nonneg_left (u 138 (by decide)) k)).trans ?_
  unfold constant
  linarith


end
end CoulombR12.Fork
