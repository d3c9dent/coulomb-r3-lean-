import CoulombR12.Exceptional.Payment

/-! Proposition (exception:exceptional) of R12, including the uniform
choice of a Borel set before the quantifier over all target paths. -/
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
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

def ExceptionalBound (P : Density T) (K : Set PhasePoint) (L d D p C : ℝ) (n : ℕ) : Prop :=
  ∃ B : Set PhasePoint, MeasurableSet B ∧ volume B ≠ ⊤ ∧ volume.real B ≤ C*p^(2.03:ℝ) ∧
    ∀ z, ‖z‖ ≤ L → z ∉ B → ∀ Z ∈ good P D p n, mass P K Z d p z ≤ C*p^(0.000001:ℝ)

/-- The result holds uniformly in the compact set used to constrain the
varied preimages and in the choice of the launch phase. -/
theorem exceptional_launches (P : Density T) (tn : 0 ≤ T) (ln : 0 ≤ L) (dn : 0 ≤ D)
    (dp : 0 < d) {M : ℝ} (mn : 0 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ K : Set PhasePoint, IsClosed K →
      (∀ x ∈ K, ‖x‖ ≤ L) → TotalBound P K (domainSize P L) d D p M →
      ExceptionalBound P K L d D p C n := by
  let R := domainSize P L
  have rp : 0 < R := domain_pos P tn ln
  obtain ⟨F,f⟩ := windows P
  obtain ⟨B,b,h⟩ := discard_bound P M (F.card * packConstant R) mn
    (mul_nonneg (Nat.cast_nonneg _) (pack_nn _))
  have e := testCost_nn P R tn dn F n
  refine ⟨1+B+testCost P R D F n,by positivity,?_⟩
  filter_upwards [shared_all P tn R d dn F,Rank.rank_bound P tn rp.le dn,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos dp))] with p g i hp pu pd K k w y
  have pp : 0 < p := hp
  have hu : p ≤ 1 := (show p < 1 from pu).le
  have hd : p ≤ d/2 := (show p < d/2 from pd).le
  let U := commonSites P K R d D p F
  have j : MeasurableSet U := (common_closed P tn k R d p dn F).measurableSet
  obtain ⟨m,a⟩ := h K k.measurableSet U j R d D p pp hu y (g hd K k)
  refine ⟨_,discarded_meas P k.measurableSet R d D p j,m,
    a.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩
  intro z hz safe Z hz'
  rw [mass_eq P k w ln Z.continuous]
  exact (test_bound tn dn pp hu hd k f i (motion_bound P hz) hz' safe).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Exceptional
end
end CoulombR12
