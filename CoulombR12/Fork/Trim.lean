import CoulombR12.Fork.Law
import CoulombR12.Fork.Survival

/-! Remove both small-velocity balls and apply the two remaining density factors. -/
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

def bill (T R r : ℝ) := 2 * (T*(257*unitBallVolumeR3*r^2)) * mass T R

lemma bill_nn (tn : 0 ≤ T) (R r : ℝ) : 0 ≤ bill T R r := by
  unfold bill mass
  have := unitBallVolumeR3_nonneg
  positivity

lemma pair_law (h : 0 < R) (rp : 0 < r) (m : MeasurableSet U)
    (u : U ⊆ valid T R r ×ˢ valid T R r) :
    ((law T R).prod (law T R)) U ≤
      ENNReal.ofReal r⁻¹ * ENNReal.ofReal r⁻¹ * volume U := by
  have := law_finite T h
  have a := law_restrict T h rp
  have g := Measure.le_iff'.mp (Measure.prod_mono a a) U
  rw [Measure.prod_restrict,Measure.restrict_apply m,inter_eq_left.mpr u,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,smul_apply,smul_eq_mul] at g
  exact g

theorem trim (tn : 0 ≤ T) (P : Density T) (f : Continuous X) (g : Continuous Y)
    (x y : R3) (p : ℝ) (h : 0 < R) (rp : 0 < r) :
    ((law T R).prod (law T R)) (hit P X Y x y R p 0) ≤
      ENNReal.ofReal (bill T R r) + ENNReal.ofReal r⁻¹ * ENNReal.ofReal r⁻¹ *
        volume (hit P X Y x y R p r) := by
  have := law_finite T h
  let U := low r ×ˢ (univ : Set Launch)
  let V := (univ : Set Launch) ×ˢ low r
  have sub : hit P X Y x y R p 0 ⊆ (U ∪ V) ∪ hit P X Y x y R p r := by
    rintro ⟨a,b⟩ ⟨t,⟨j,k⟩,w⟩
    by_cases e : ‖a.2‖ ≤ r
    · exact Or.inl (Or.inl ⟨⟨trivial,mem_closedBall_zero_iff.mpr e⟩,trivial⟩)
    by_cases o : ‖b.2‖ ≤ r
    · exact Or.inl (Or.inr ⟨trivial,trivial,mem_closedBall_zero_iff.mpr o⟩)
    exact Or.inr ⟨t,⟨⟨j.1,le_of_not_ge e,j.2.2⟩,⟨k.1,le_of_not_ge o,k.2.2⟩⟩,w⟩
  refine (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add ?_
    (pair_law h rp (hit_closed P f g x y R p r).measurableSet (fun _ a =>
      (Classical.choose_spec a).1))))
  refine (measure_union_le ..).trans ?_
  unfold U V
  rw [Measure.prod_prod,Measure.prod_prod,mul_comm (law T R univ)]
  have z := mul_le_mul' (low_cost T h rp) (law_cost tn h)
  refine (add_le_add z z).trans_eq ?_
  have := unitBallVolumeR3_nonneg
  rw [← two_mul,← ENNReal.ofReal_mul tn,← mul_assoc,
    show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  rfl

end
end CoulombR12.Fork
