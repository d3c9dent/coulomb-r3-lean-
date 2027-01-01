import CoulombR12.Exceptional.Rank.Lines

/-! (exception:rankbound) with a direct bound on the projection. The
large-minor case needs no assumption on the length of the target piece. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
namespace Rank
variable {M : ℝ} {Y : Piece} {j y : R3} {J : Set ℝ}

def price (R T : ℝ) : Direction → ℝ
  | none => (velocities (2*R+1)).real univ * lineCost T T
  | some _ => (times T).real univ * ((velocities (R+1)).real univ * lineCost 1 T)

def charge (R T : ℝ) := ∑ i : Direction, price R T i

lemma charge_nn (R : ℝ) (tn : 0 ≤ T) : 0 ≤ charge R T := by
  refine Finset.sum_nonneg fun i _ => ?_
  cases i with
  | none =>
    rw [price,lineCost]
    exact mul_nonneg measureReal_nonneg (by positivity)
  | some m =>
    rw [price,lineCost]
    exact mul_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg (by positivity))

theorem line_total (tn : 0 ≤ T) (dn : 0 ≤ D) (pp : 0 < p) (pu : p ≤ 1)
    (ac : Accurate p (factor P R D)) (hY : Approx P D p Y I) (k : IsClosed I)
    (z : PhasePoint) (i : Direction) :
    (launches T R).real (event P Y R p I i z) ≤ price R T i * p^(0.105:ℝ) := by
  have u := (event_closed P tn Y R p k i z).measurableSet
  cases i with
  | none =>
    let F := {e : ℝ × R3 | (e.1,shifted P z e.1 e.2) ∈ event P Y R p I none z}
    have h : Continuous fun e : ℝ × R3 => (e.1,shifted P z e.1 e.2) :=
      continuous_fst.prodMk (((P.curve_cont 0 z).snd.comp continuous_fst).add continuous_snd)
    have m : MeasurableSet F := u.preimage h.measurable
    rw [price,mul_assoc]
    refine le_trans (translate_test u m (P.curve_cont 0 z).snd ?_)
      (sliced_bound m (fun v _ => line_date tn dn pp pu ac hY z v))
    intro a _ v _ h
    rw [add_comm] at h
    refine ⟨?_,h⟩
    obtain ⟨t,_,e⟩ := h
    exact (shifted_norm _ v e.2.1 e.2.2.1).trans_lt (lt_add_one _)
  | some i =>
    rw [price,mul_assoc,mul_assoc]
    refine fibre_bound (μ:=times T) (ν:=velocities R) u (Eventually.of_forall ?_)
    intro a
    have m := u.preimage (measurable_const (a:=a) |>.prodMk measurable_id)
    exact average_axis m _ (axis_norm i).le (line_velocity tn dn pp pu ac hY i z a)

def major (P : Density T) (Y : Piece) (R p : ℝ) (I : Set ℝ) (z : PhasePoint) :=
  ⋃ i : Direction, event P Y R p I i z

theorem major_meas (P : Density T) (tn : 0 ≤ T) (Y : Piece) (R p : ℝ)
    (k : IsClosed I) (z : PhasePoint) : MeasurableSet (major P Y R p I z) :=
  MeasurableSet.iUnion fun i => (event_closed P tn Y R p k i z).measurableSet

theorem rank_bound (P : Density T) (tn : 0 ≤ T) (rn : 0 ≤ R) (dn : 0 ≤ D) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (Y : Piece) (I : Set ℝ), IsClosed I → Approx P D p Y I →
      ∀ z : PhasePoint, (launches T R).real (major P Y R p I z) ≤ charge R T * p^(0.1:ℝ) := by
  filter_upwards [accuracy (factor_nn P rn D),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with p g hp pu Y I k y z
  have pp : 0 < p := hp
  have h : p ≤ 1 := (show p < 1 from pu).le
  refine (measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum (fun i _ => line_total tn dn pp h g y k z i)).trans ?_)
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (mono pp h (by norm_num)) (charge_nn R tn)

end Rank
end Exceptional
end
end CoulombR12
