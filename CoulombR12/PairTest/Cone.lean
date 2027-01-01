import CoulombR12.PairTest.Chart

/-! A nonzero limiting velocity score difference gives a whole ball of positive exponential growth in each small scale. -/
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

def exponent (A : PhasePoint → R3) (N C : ℝ) (q : Pair) :=
  test A q/N - C/(N*‖gap q‖)

/-- This expression has no singularity at r=0 provided the two
directions have different positions. -/
def profile (a : Pair) (A : PhasePoint → R3) (N C : ℝ) (p : ℝ × Pair) :=
  ⟪coulombK (gap p.2),diff A (shift a p.1 p.2)⟫/N - C*p.1/(N*‖gap p.2‖)

lemma scaled (m : gap a = 0) (rp : 0 < r) (A : PhasePoint → R3) (N C : ℝ) (u : Pair) :
    r^2 * exponent A N C (shift a r u) = profile a A N C (r,u) := by
  simp only [exponent,profile,mul_sub,←mul_div_assoc,kernel m rp,gap_shift m,norm_smul,
    Real.norm_of_nonneg rp.le]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

lemma change (a : Pair) : Continuous (fun p : ℝ × Pair => shift a p.1 p.2) := by
  exact continuous_const.add (continuous_fst.smul continuous_snd)

lemma regular (nz : gap u ≠ 0) (np : 0 < N)
    (v : ContinuousAt A a.1) (w : ContinuousAt A a.2) (C : ℝ) :
    ContinuousAt (profile a A N C) (0,u) := by
  have ds : ContinuousAt (fun p : ℝ × Pair => diff A (shift a p.1 p.2)) (0,u) := by
    apply ContinuousAt.comp (g:=diff A) _ (change a).continuousAt
    simpa only [shift,zero_smul,add_zero] using diff_cont v w
  have h : ContinuousAt (fun p : ℝ × Pair => coulombK (gap p.2)) (0,u) :=
    ContinuousAt.comp (g:=fun v => coulombK (gap v)) (f:=Prod.snd)
      (x:=((0:ℝ),u)) (cont nz) continuousAt_snd
  exact ((h.inner ds).div_const N).sub
    ((continuousAt_const.mul continuousAt_fst).div
      (continuousAt_const.mul (gap_cont.comp continuous_snd).continuousAt.norm)
      (mul_ne_zero np.ne' (norm_ne_zero_iff.mpr nz)))

lemma ray_pos (d : diff A a ≠ 0) (np : 0 < N) (C : ℝ) :
    0 < profile a A N C (0,ray (diff A a)) := by
  simp only [profile,gap_ray,shift,zero_smul,add_zero,mul_zero,zero_div,sub_zero]
  rw [real_inner_comm,inner_coulombK_self]
  exact div_pos (inv_pos.mpr (norm_pos_iff.mpr d)) np

lemma patch (l : E ∈ 𝓝 a) (m : gap a = 0)
    (v : ContinuousAt A a.1) (w : ContinuousAt A a.2)
    (d : diff A a ≠ 0) (np : 0 < N) (C : ℝ) :
    ∃ c b : ℝ, 0 < c ∧ 0 < b ∧ ∀ r ∈ Ioo (0:ℝ) b,
      ∀ y ∈ ball (shift a r (ray (diff A a))) (r*b), y ∈ E ∧ c/r^2 ≤ exponent A N C y := by
  let u := ray (diff A a)
  let c := profile a A N C (0,u)/2
  have cp := ray_pos d np C
  have g : ∀ᶠ p : ℝ × Pair in 𝓝 (0,u), shift a p.1 p.2 ∈ E :=
    (change a).continuousAt.preimage_mem_nhds (by simpa [shift] using l)
  have nz : gap u ≠ 0 := by simpa [u,gap_ray] using d
  have h : ∀ᶠ p in 𝓝 (0,u), c < profile a A N C p :=
    (regular nz np v w C).eventually (lt_mem_nhds (half_lt_self cp))
  obtain ⟨b,bp,q⟩ := Metric.eventually_nhds_iff.mp (g.and h)
  refine ⟨c,b,half_pos cp,bp,?_⟩
  intro r hr y hy
  let z := r⁻¹ • (y-a)
  have i : shift a r z = y := by simp [shift,z,smul_inv_smul₀ hr.1.ne']
  have a₀ : dist z u < b := by
    have e : y - shift a r u = r • (z-u) := by
      rw [smul_sub,show r • z = y-a from smul_inv_smul₀ hr.1.ne' _,shift]
      abel
    rw [dist_eq_norm]
    rw [mem_ball,dist_eq_norm,e,norm_smul,Real.norm_of_nonneg hr.1.le] at hy
    exact (mul_lt_mul_iff_right₀ hr.1).mp hy
  have j : dist (r,z) ((0:ℝ),u) < b := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos hr.1]
    exact ⟨hr.2,a₀⟩
  have k := q j
  change shift a r z ∈ E ∧ c < profile a A N C (r,z) at k
  rw [←scaled m hr.1,i] at k
  exact ⟨k.1,(div_le_iff₀' (pow_pos hr.1 2)).mpr k.2.le⟩

end
end CoulombR12.PairTest
