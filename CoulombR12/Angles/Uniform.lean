import CoulombR12.Angles.Edges

/-! Uniform constants shared by the entire list of tests. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages
namespace Angles
open Profile
variable {k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {ε β : ℝ}
  {T Tbar A₀ C c Cq L Θ R ℓ N Q ν χ U V : ℝ}


structure Calibration (B : VlasovBackground) where
  tol : ℝ
  c : ℝ
  C : ℝ
  Cq : ℝ
  theta : ℝ
  H : ℝ
  ep : 0 < tol
  cp : 0 < c
  Cp : 0 < C
  cq : 1 ≤ Cq
  tp : 0 < theta
  hp : 0 < H

namespace Calibration
variable (D : Calibration B)

def K2 := 2*cost B.T (cell B.T B.L0) D.c 2
def K3 := cost B.T (cell B.T B.L0) D.c 3
theorem pos2 : 0 < D.K2 := mul_pos (by norm_num) (cost_pos _ _ D.cp 2)
theorem pos3 : 0 < D.K3 := cost_pos _ _ D.cp 3

def Applies (e : LocalEdge P) :=
  ∃ F : Profile P e.left e.right,
    F.Q = e.initialScale ∧ F.c = D.c ∧ F.C = D.C ∧ F.Cq = D.Cq ∧
    F.stop = B.T ∧ F.lag = cell B.T B.L0 ∧
    pulseTheta P.N F.p F.Q ≤ D.theta ∧ F.h ≤ D.H

def Supply (β : ℝ) :=
  ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B n Ω} {w : Ω} {s : ℝ}
    {P : GroupSystem n}, IsPhysicalSystem B S w s P →
    ∀ {G : SimpleGraph (Fin n)},
    (∀ U : Finset (Fin n), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U) →
    ∀ e : LocalEdge P, Individual.Isolated B e D.tol → D.Applies e

theorem exists_uniform (B : VlasovBackground) (β : ℝ) : ∃ D : Calibration B, D.Supply β := by
  obtain ⟨ε,c,C,Cq,Θ,H,hε,hc,hC,hq,ht,hh,p⟩ := localProfiles_of_bulk B β
  refine ⟨⟨ε,c,C,Cq,Θ,H,hε,hc,hC,hq,ht,hh⟩,?_⟩
  intro n Ω _ S w s P hp G hg e he
  exact p hp hg e (Individual.relative hp he)

def qf := D.Cq * (1+Real.log D.Cq)^2
def lower := min ((4 * D.C ^ 2 * D.Cq ^ 2)⁻¹) (((8 * D.C ^ 3) * D.qf)⁻¹)
theorem lp : 0 < D.lower := by
  have u := zero_lt_one.trans_le D.cq
  have f : 0 < D.qf := by unfold qf; positivity [Real.log_nonneg D.cq]
  unfold lower
  positivity [D.Cp]

theorem lower_bound (a : 0 < A₀) (b : 0 < Tbar) (n : 3 ≤ P.N)
    (e : LocalEdge P) (r : D.Applies e) :
    (A₀ * Real.log P.N)⁻¹ * D.lower * (P.N * e.initialScale ^ 2 * angle e ^ 2) ≤
      (e.omega B.T Tbar A₀).real univ := by
  obtain ⟨F,q,_,x,y,t,_,_,_⟩ := r
  have h := F.law.st.trans_eq t
  have i : F.qFactor = D.qf := by unfold Profile.qFactor qf; rw [y]
  have j := F.totalWeight_lower B.hT a n h
  rw [x,y,i,← mul_assoc] at j
  rw [from_weight F q,show (e.omega B.T Tbar A₀).real univ =
    P.totalWeight e.left e.right B.T A₀ from
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT b a n h]
  exact j

theorem threshold (a : 0 < A₀) (params : LocalTestParams) :
    ∀ᶠ n : ℝ in atTop, n ^ (-params.chi) ≤ (A₀ * Real.log n)⁻¹ * D.lower := by
  have hK := D.lp
  filter_upwards [eventually_log_lt_power params.chi_pos (show 0 < A₀ / D.lower by positivity),
    eventually_gt_atTop (1:ℝ)] with n h hn
  rw [div_mul_eq_mul_div, div_lt_iff₀ hK] at h
  have np := zero_lt_one.trans hn
  rw [Real.rpow_neg np.le]
  have hAP := mul_pos a (Real.log_pos hn)
  have hχ := Real.rpow_pos_of_pos np params.chi
  rw [← div_eq_inv_mul,inv_eq_one_div,div_le_div_iff₀ hχ hAP]
  simpa only [one_mul,mul_comm] using h.le

end Calibration
end Angles
end Passages
end
end CoulombR12
