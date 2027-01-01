import CoulombR12.Rectangular.Approximation

/-! Coordinate blocks, small singular values and bounds on the two-column minors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Rectangular
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
open Exceptional Returns
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- The two basic inclusions and the observation-time vector. -/
def vel : R3 →L[ℝ] Five := (WithLp.prodContinuousLinearEquiv 2 ℝ R3 PairTime).symm.toContinuousLinearMap.comp
  (ContinuousLinearMap.inl ℝ R3 PairTime)

def date : Five := WithLp.toLp 2 (0,WithLp.toLp 2 (1,0))
def obs : Five := WithLp.toLp 2 (0,WithLp.toLp 2 (0,1))

@[simp] lemma norm_vel (w : R3) : ‖vel w‖ = ‖w‖ :=
  WithLp.norm_toLp_fst 2 R3 PairTime w

@[simp] lemma norm_date : ‖date‖ = 1 := by
  rw [date,WithLp.norm_toLp_snd,WithLp.norm_toLp_fst,norm_one]

@[simp] lemma norm_obs : ‖obs‖ = 1 := by
  rw [obs,WithLp.norm_toLp_snd,WithLp.norm_toLp_snd,norm_one]

def combine (B : R3 →L[ℝ] R3) (y j : R3) : Matrix :=
  B.comp (WithLp.fstL 2 ℝ R3 PairTime) +
    ((WithLp.fstL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ R3 PairTime)).smulRight y +
    ((WithLp.sndL 2 ℝ ℝ ℝ).comp (WithLp.sndL 2 ℝ R3 PairTime)).smulRight j

variable {B : R3 →L[ℝ] R3} {j : R3}
@[simp] lemma combine_apply (B : R3 →L[ℝ] R3) (y j : R3) (h : Five) :
    combine B y j h = B h.fst + h.snd.fst • y + h.snd.snd • j := rfl

lemma at_vel (B : R3 →L[ℝ] R3) (y j w : R3) : combine B y j (vel w) = B w := by
  change B w + (0:ℝ) • y + (0:ℝ) • j = _
  simp

lemma at_date (B : R3 →L[ℝ] R3) (y j : R3) : combine B y j date = y := by
  change B 0 + (1:ℝ) • y + (0:ℝ) • j = _
  simp

lemma at_obs (B : R3 →L[ℝ] R3) (y j : R3) : combine B y j obs = j := by
  change B 0 + (0:ℝ) • y + (1:ℝ) • j = _
  simp

lemma five_bound (h : Five) : ‖h.fst‖ ≤ ‖h‖ ∧ |h.snd.fst| ≤ ‖h‖ ∧ |h.snd.snd| ≤ ‖h‖ :=
  ⟨WithLp.norm_fst_le _ h, (WithLp.norm_fst_le _ h.snd).trans (WithLp.norm_snd_le _ h),
    (WithLp.norm_snd_le _ h.snd).trans (WithLp.norm_snd_le _ h)⟩

theorem thin (le : sigma (combine B y j) 1 ≤ r) : Thin B r := by
  let A := combine B y j
  refine ⟨(innerSL ℝ (basis A 0)).comp vel,?_⟩
  intro w hw
  have i := small_plane A (h₀:=vel w) hw
  rw [show A = combine B y j from rfl,at_vel,norm_vel] at i
  exact i.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

theorem flat (le : sigma (combine B y j) 1 ≤ r)
    (n : ∀ h : Five, ‖h‖ ≤ 1 → ‖combine B y j h‖ ≤ L) :
    Flat B y j (4*L*r) := by
  intro f hf
  have ln := (norm_nonneg _).trans (n obs norm_obs.le)
  have e (h : Five) (hh : ‖h‖ = 1) := (pair_minor hf norm_obs.le hh.le n).trans
    (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4*L))
  refine ⟨fun i => ?_,?_⟩
  · simpa only [at_obs,at_vel] using e (vel (axis i)) (by rw [norm_vel,axis_norm])
  simpa only [at_obs,at_date] using e date norm_date

end
end CoulombR12.Rectangular
