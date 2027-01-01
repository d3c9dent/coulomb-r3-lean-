import CoulombR12.ElasticRank.Time

/-! The sharp linear seed estimate and all analytic inputs under (S) and (T). -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticRank
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Exceptional (dFlow blockA blockB dFlow_deriv dFlow_cont blockB_cont)
open Returns (growth)
open scoped RealInnerProductSpace Interval
variable {T a b s t r c d ε δ : ℝ} {x v w ξ η : R3} {z y : PhasePoint} {P : Density T}
attribute [local irreducible] Density.move
open Shooting Returns
open Exceptional (dPos)
variable {R p α : ℝ} {K : Set PhasePoint}
open RankTest
variable {u u' v' : R3} {q : Pair} {w₁ w₂ : R3} {p₁ p₂ : ℝ}
set_option maxHeartbeats 430000
attribute [local irreducible] rank RankTest.matrix

variable {W : Weights} {μ : Measure PhasePoint} {n : ℕ} {S₀ : Threshold W μ}
    {A : Seed} {B C : ℝ}

/-- The full seed estimate is linear in the tolerance before any price
is paid to absorb constants, uniformly over the threshold and the index. -/
theorem volume (P : Density T) (ht : 0 ≤ T) (m : IsClosed K)
    (h : Secants.Two P K) (l : Later P K) (k : ∀ z, 0 < W.θ z → z ∈ K)
    (hr : 0 < R) (hd : 0 < d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ p : ℝ, 0 < p → p ≤ δ →
      ∀ {μ : Measure PhasePoint} (S₀ : Threshold W μ) (n : ℕ),
        (seeds T R).real (selected P S₀ R d p n) ≤ C*p := by
  obtain ⟨δ,C,b,c,g⟩ := all_dates P ht m h l R (half_pos hd)
  have y := duration_pos P ht hr hd
  refine ⟨min 1 (δ/2),4*C/duration P R d,lt_min one_pos (half_pos b),by positivity,?_⟩
  intro p hp hu μ S₀ n
  obtain ⟨u,v⟩ := le_min_iff.mp hu
  apply le_of_mul_le_mul_left _ (mul_pos y hp)
  exact ((duration_estimate P ht m k hr hd hp u S₀ n).trans
    (g _ (by positivity) (by linarith))).trans_eq (by field_simp; ring)

theorem absorb (b : 0 < δ) (_c : 0 ≤ C) (e : 0 < α) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 < p → p ≤ (n:ℝ)^(-α) →
      p ≤ δ ∧ C*p ≤ p^(1/3:ℝ) := by
  have h := (tendsto_rpow_atTop e).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have k := (tendsto_rpow_atTop (by positivity : 0 < α*(2/3))).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop δ⁻¹),
    k.eventually (eventually_gt_atTop C),eventually_gt_atTop 0] with n h₁ h₂ i p hp hu
  have np : 0 < (n:ℝ) := by exact_mod_cast i
  change δ⁻¹ < (n:ℝ)^α at h₁
  change C < (n:ℝ)^(α*(2/3)) at h₂
  have m : C ≤ p^(-(2/3):ℝ) := by
    apply h₂.le.trans
    rw [show α*(2/3) = -α * -(2/3) by ring,Real.rpow_mul np.le]
    exact Real.rpow_le_rpow_of_nonpos hp hu (by norm_num)
  constructor
  · apply hu.trans
    rw [Real.rpow_neg np.le]
    exact inv_le_comm₀ (by positivity) b |>.mpr h₁.le
  apply (mul_le_mul_of_nonneg_right m hp.le).trans_eq
  rw [← Real.rpow_add_one hp.ne',show -(2/3:ℝ)+1=1/3 by norm_num]

theorem admissible (P : Density T) (ht : 0 ≤ T) (hs : RankTest.S P)
    (hc : ConditionT P) : ∃ W : Weights, Admissible W P ∧ ∀ z ∈ occupied P, W.θ z = 1 := by
  obtain ⟨r,hr,h,l⟩ := buffer P ht hs hc
  let W := weights (occupied P) r
  have t : ∀ z, 0 < W.θ z → z ∈ tube (occupied P) r :=
    fun _ e => cut_tube (RankTest.nonempty P ht) hr e
  refine ⟨W,⟨cut_mass P ht r,cut_returns P ht hr h,?_⟩,fun z hz => cut_one hz _⟩
  intro μ S₀ _ R d α hR hd hα
  obtain ⟨δ,C,b,c,g⟩ := volume P ht
    (compact_tube (compact_occupied P ht) r).isClosed h l t hR hd
  filter_upwards [absorb b c hα] with n h' p hp u
  exact (g p hp (h' p hp u).1 S₀ n).trans (h' p hp u).2

end
end CoulombR12.ElasticRank
