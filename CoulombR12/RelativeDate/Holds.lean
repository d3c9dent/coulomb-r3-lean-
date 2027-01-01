import CoulombR12.DatedForce.Ready

/-! Persistence at the relative speed scale. The launch and the distant visit retain their absolute times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

def Bounded (P : Density T) (H : Force T) (z : Twin) (U : ℝ) :=
  ∀ r ∈ Icc 0 T, dist (H.go P 0 r z.1).2 ((0:Force T).go P 0 r z.2).2 ≤ U

def Test (P : Density T) (H : Force T) (K : Set PhasePoint) (d p q U : ℝ) :=
  {x : Twin × ℝ | x ∈ Visit P H K d p q ∧ Bounded P H x.1 U}

lemma holds (v : Speed P H K R) (up : 0 < U) (dp : 0 < d)
    (pp : 0 < p) (qp : 0 < q) (qu : q ≤ Q)
    (e : (z,s) ∈ Test P H K d p q (2*U*Q)) :
    ∃ a b, delay d U * (q/Q) ≤ b-a ∧ Icc a b ⊆ Prod.mk (z,s) ⁻¹' Screen P H K R d p q := by
  obtain ⟨⟨m,l,hs,hp,t,ht,g,y⟩,vel⟩ := e
  have cp := qp.trans_le qu
  have u : delay d U*(q/Q) ≤ d/2 :=
    (mul_le_of_le_one_right (delay_pos dp up).le ((div_le_one cp).mpr qu)).trans (min_le_left ..)
  obtain ⟨a,b,ha,hb,h,j⟩ := Returns.inward_interval hs ht g u
  refine ⟨a,b,h,fun x hx => ?_⟩
  have ix := Icc_subset_Icc ha hb hx
  have b := v z m l _ hs
  refine record_of_hit P H 0 z m l hs ix (j _ hx).1 b.1 b.2 (hp.trans_lt (by linarith)) ?_
  have h₁ := gap_move P H 0 z ht ix vel
  have z₁ : 2*U*Q * (delay d U*(q/Q)) ≤ q := by
    rw [show 2*U*Q * (delay d U*(q/Q)) = (2*U*delay d U)*q by field_simp]
    exact mul_le_of_le_one_left qp.le ((mul_le_mul_of_nonneg_left (min_le_right ..)
      (by positivity : 0 ≤ 2*U)).trans_eq (mul_one_div_cancel (by positivity)))
  linarith only [h₁,y,(mul_le_mul_of_nonneg_left (j _ hx).2 (by positivity : 0 ≤ 2*U*Q)).trans z₁]

end
end CoulombR12.RelativeDate
