import CoulombR12.JumpPin.Launch

/-! Joint volume bound without a lower cutoff on the corrected relative speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
open CoulombR3.Section2.Background MarkPins
open DatedPin (Pin factor limit visit)
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}
    {a s t u C D M r A N q : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
    {Y : Set Pin} {w : Pin}
attribute [local irreducible] Density.move

def smallCost (T A D C L : ℝ) :=
  volume.real (closedBall (0:PhasePoint) D) * ((T+A) * (unitBallVolumeR3*C^3*L^2))

theorem slow (cp : 1 ≤ C) (qp : 0 < Q) (ap : 0 ≤ A)
    (s : Q ≤ limit F C M*p) (o : enlarged J p ⊆ closedBall 0 D)
    (h : ∀ x ∈ Y, Launch F J p Q C M A x) :
    volume Y ≤ ENNReal.ofReal (smallCost T A D C (limit F C M)*Q*p^2) := by
  let V := closedBall (0:PhasePoint) D
  have cl := zero_lt_one.trans_le cp
  have sub : Y ⊆ V ×ˢ Icc (-A) T ×ˢ closedBall 0 (C*Q) :=
    fun x i => ⟨o (h x i).parent,(h x i).time,mem_closedBall_zero_iff.mpr (h x i).speed⟩
  apply (measure_mono sub).trans
  have k : volume V = ENNReal.ofReal (volume.real V) :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have t := add_nonneg (Initial.ends F) ap
  rw [Measure.volume_eq_prod,Measure.prod_prod,k,
    show (volume : Measure (ℝ × R3)) = volume.prod volume from rfl,Measure.prod_prod,
    Real.volume_Icc,sub_neg_eq_add,IntervalBackground.volume_closedBall_R3 _ (by positivity),
    ←ENNReal.ofReal_mul t,←ENNReal.ofReal_mul measureReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = volume.real V * ((T+A) * (unitBallVolumeR3*C^3*Q*Q^2)) := by ring
    _ ≤ volume.real V * ((T+A) * (unitBallVolumeR3*C^3*Q*(limit F C M*p)^2)) := by
      have := unitBallVolumeR3_nonneg
      gcongr
    _ = _ := by unfold V smallCost;ring

theorem volume_bound (h : returnCondition W F.toDensity) (S₀ : Threshold W μ)
    (D : ℝ) (cl : 1 ≤ C) (ap : 0 ≤ A) (mp : 0 ≤ M)
    (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
      Buffered S₀ c n K → ∀ (J : Set PhasePoint) (p Q : ℝ), enlarged J (factor F C M*p) ⊆ K →
      (n:ℝ)^(-B) ≤ p → 0 < Q → ∀ Y : Set Pin, (∀ x ∈ Y, Launch F J p Q C M A x) →
      volume Y ≤ ENNReal.ofReal ((n:ℝ)^η * Q * p^2) := by
  obtain ⟨R,rp,g⟩ := reference_range F.toDensity D
  have cp := zero_lt_one.trans_le cl
  filter_upwards [DatedPin.count h S₀ rp (half_pos (Initial.lag_pos F)) (half_pos he) hB hc,
    absorb_constant (largeCost F C M) he,Subpower.const (smallCost T A D C (limit F C M)) η he,
    eventually_gt_atTop 0] with n j b y np K m k i J p Q o l q Y f
  have hn : 0 < (n:ℝ) := by exact_mod_cast np
  have pp := (Real.rpow_pos_of_pos hn _).trans_le l
  have ph := le_mul_of_one_le_left pp.le (DatedPin.factor_lo F cp mp)
  rcases le_or_gt Q (limit F C M*p) with s|s
  · have j' : enlarged J p ⊆ K := by
      rintro x ⟨z,hz,d⟩
      exact o ⟨z,hz,d.trans ph⟩
    apply (slow cl q ap s (j'.trans k) f).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right y q.le) (sq_nonneg _))
  have z : factor F C M*p ≤ widen F (factor F C M*p) :=
    le_mul_of_one_le_left (pp.le.trans ph) (le_add_of_nonneg_right (by positivity [growth_pos F.toDensity]))
  have w : widen F (factor F C M*p) ≤ limit F C M*p := by
    unfold widen
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) pp.le
  have ql := le_mul_of_one_le_left q.le cl
  have w₁ : Q ≤ 2*growth F.toDensity*(C*Q) :=
    ql.trans (LaunchTest.speed_le (P:=F.toDensity) (Initial.ends F) (q.trans_le ql))
  obtain ⟨fin,cost⟩ := j K m i _ _ ((l.trans ph).trans z) ((w.trans s.le).trans w₁)
  have t := fast (n:=n) (η:=η) cl q pp mp s o
    (fun t ht x hx => g t ht x (mem_closedBall_zero_iff.mp (k hx))) f (MarkPins.outer fin cost)
  exact t.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right b q.le) (sq_nonneg _)))


end
end CoulombR12.JumpPin
