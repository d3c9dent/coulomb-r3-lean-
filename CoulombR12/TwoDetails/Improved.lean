import CoulombR12.TwoDetails.Lift

/-! Both intermediate inequalities in the gain at a shared free vertex, using the smaller of the two speeds without selecting the edge in advance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

variable {p' q' : ℝ}

lemma pay (lp : 0 < ℓ) (bp : 0 < b) (mp : 0 < β) (qp : 0 < q) (qp' : 0 < q')
    (vp : 0 < ψ) (a : ψ ≤ q) (a' : ψ ≤ q') (h : β ≤ ℓ*ψ) :
    ψ^2/(q*q')*(b/ℓ) ≤ ψ*(b/β) := by
  have d := (div_le_one (mul_pos qp qp')).mpr (show ψ^2 ≤ q*q' by
    rw [sq];exact mul_le_mul a a' vp.le qp.le)
  refine (mul_le_of_le_one_left (by positivity : 0 ≤ b/ℓ) d).trans ?_
  rw [←mul_div_assoc,div_le_div_iff₀ lp mp]
  exact (mul_le_mul_of_nonneg_left h bp.le).trans_eq (by ring)

theorem improve (cut : Cutoffs b β R) (hl : β ≤ ℓ) (qp : 0 < q) (qp' : 0 < q')
    (h : β ≤ ℓ * min q q') (cn : 0 ≤ C) (J : Set ℝ) (X Z : ℝ → PhasePoint) :
    ENNReal.ofReal (C * ((min q q')^2/(q*q')*(b/ℓ))) * peak J b ℓ X Z ≤
      ENNReal.ofReal (C*min q q'*(b/β)) * peak J b ℓ X Z ∧
    ENNReal.ofReal (C*min q q'*(b/β)) * peak J b ℓ X Z ≤
      ENNReal.ofReal (C*min q q') * peak J b (max ℓ R) X Z := by
  have p := lt_min qp qp'
  refine ⟨mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl,?_⟩
  · rw [mul_assoc C (min q q')]
    exact mul_le_mul_of_nonneg_left (pay (cut.mid.trans_le hl) cut.pos cut.mid qp qp'
      p (min_le_left ..) (min_le_right ..) h) cn
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*min q q'),mul_assoc]
  exact mul_le_mul' le_rfl (enlarge cut hl J X Z)

end
end CoulombR12.TwoDetails
