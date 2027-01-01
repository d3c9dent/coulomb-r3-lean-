import CoulombR12.PairTest.Chart

/-! Explicit growth against Lebesgue volume on two full phase coordinates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairTest
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace ContDiff
open CoulombR3.Section4.Marginal (tv tv_le gaps)
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
variable {a q u : Pair} {d e : R3} {r s t c C b N : ℝ}
    {A : PhasePoint → R3} {P Q : Measure Pair} {E : Set Pair}

/-- A positive term of order r⁻² in the exponent defeats any fixed
twelve-dimensional volume loss. -/
lemma growth (cp : 0 < c) (bp : 0 < b) (H : ℝ) :
    ∃ r ∈ Ioo (0:ℝ) b, H < (r*b)^12 * Real.exp (c/r^2) := by
  let P := b^12 * c^7 / (Nat.factorial 7:ℝ)
  have q : 0 < P := by unfold P;positivity
  have d : Tendsto (fun r : ℝ => H * r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuousAt_id (x:=(0:ℝ))).pow 2).const_mul H).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi _))
  obtain ⟨r,a,i,l⟩ := ((d.eventually (gt_mem_nhds q)).and
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds bp)))).exists
  have h : 0 < r := i
  refine ⟨r,⟨h,l⟩,lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (c/r^2) (by positivity) 7) (by positivity))⟩
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos h)).mp
  refine lt_of_lt_of_eq a ?_
  unfold P
  field_simp

def mass := unitBallVolumeR3^4

lemma mass_pos : 0 < mass := pow_pos IntervalBackground.unitBallVolumeR3_pos _

lemma phase_ball (a : PhasePoint) (bp : 0 < b) :
    volume.real (ball a b) = (b^3*unitBallVolumeR3)^2 := by
  rcases a with ⟨x,v⟩
  rw [← ball_prod_same,Measure.volume_eq_prod,measureReal_prod_prod,
    volume_real_ball_R3 _ bp.le,volume_real_ball_R3 _ bp.le,pow_two]

lemma size (a : Pair) (bp : 0 < b) :
    volume.real (ball a b) = b^12*mass := by
  rcases a with ⟨x,y⟩
  rw [← ball_prod_same,Measure.volume_eq_prod,measureReal_prod_prod,
    phase_ball _ bp,phase_ball _ bp,mass]
  ring

end
end CoulombR12.PairTest
