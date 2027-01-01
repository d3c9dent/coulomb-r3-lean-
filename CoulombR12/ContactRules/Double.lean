import CoulombR12.ContactRules.Vertex

/-! Two contacts may drop their unit-scale velocity tests independently. Either lower bound on pq gives a bounded coefficient. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ContactRules
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2
open scoped Interval
open ProbabilityTheory
variable {B : IntervalBackground} {C p q p' q' s t b D L R lam : ℝ}
  {X V Z U V' U' : ℝ → R3} {J : Set ℝ} {z : PhasePoint}
  {skip left right : Bool} {k n : ℕ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

def ratio (p q p' q' : ℝ) := max (p/q') (p'/q)

theorem scale (qp : 0 < q) (rp : 0 < q') (p p' : ℝ) :
    q*q'*ratio p q p' q' = max (p*q) (p'*q') := by
  rw [ratio,mul_max_of_nonneg _ _ (mul_pos qp rp).le]
  congr 1 <;> field_simp

theorem coefficient (bp : 0 < b) (qp : 0 < q) (rp : 0 < q') (qu : q ≤ 1) (ru : q' ≤ 1)
    (cp : 0 ≤ C) (u : b ≤ p*q ∨ b ≤ p'*q') :
    b ≤ ratio p q p' q' ∧ C*b/(q*q'*ratio p q p' q') ≤ C := by
  have h : b ≤ q*q'*ratio p q p' q' := by
    rw [scale qp rp]
    exact le_max_iff.mpr u
  have a := bp.trans_le h
  have c : 0 < ratio p q p' q' := pos_of_mul_pos_right a (mul_pos qp rp).le
  exact ⟨h.trans (mul_le_of_le_one_left c.le ((mul_le_of_le_one_left rp.le qu).trans ru)),
    (div_le_iff₀ a).mpr (mul_le_mul_of_nonneg_left h cp)⟩

theorem double (m : MeasurableSet J) (d : J ⊆ Icc (-B.Tbar) B.T) (j : B.Short J)
    (bp : 0 < b) (pp : 0 < p) (qp : 0 < q) (qu : q ≤ 1)
    (pp' : 0 < p') (qp' : 0 < q') (qu' : q' ≤ 1)
    (ok : b ≤ ratio p q p' q') (ln : 0 ≤ L) (rn : 0 ≤ R)
    (hx : Measurable X) (hv : Measurable V) (hz : Measurable Z) (hu : Measurable U)
    (lip : ∀ t ∈ J, ∀ s ∈ J, ‖Z s-Z t‖ ≤ L*|t-s|)
    (r : ∀ t ∈ J, ‖X t-Z t‖ ≤ R) :
    let l := ratio p q p' q'
    (∫⁻ z, test J left C p q X V (position B z) (velocity B z) *
      test J right C p' q' (position B z) (velocity B z) Z U ∂phaseDensity (B.f 0)) ≤
      ENNReal.ofReal (B.C_WW (enlarge B C) L R*b/(q*q'*l))*BTest J b (min 1 l) X Z := by
  refine le_trans (lintegral_mono_ae ?_) (B.lemma_2_2_WW m d j (positive B C) bp
    pp qp qu pp' qp' qu' ok ln rn hx (centre_meas left q hv) hz (centre_meas right q' hu) lip r)
  filter_upwards [on_support B] with z h
  exact mul_le_mul (dominate m pp qp (endpoint ..) (inner left q h d))
    (dominate m pp' qp' (inner right q' h d) (endpoint ..)) zero_le zero_le

end
end CoulombR12.ContactRules
