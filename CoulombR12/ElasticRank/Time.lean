import CoulombR12.ElasticRank.Order
import CoulombR12.Returns.Selected

/-! Persistence with the correct time orientation of the elastic hypothesis. -/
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

theorem witness (P : Density T) (h : A ∈ selected P S₀ R d p n) :
    ∃ t ∈ Icc 0 T, d ≤ |t-A.1.1| ∧ observe A t ∈ hit P p ∧
      (0 < W.θ (pre P A.1 A.2.1) ∨ d ≤ t-A.1.1) := by
  rcases h.2 with i|⟨t,ht,l,y⟩
  · obtain ⟨t,ht,l,y⟩ := h.1.1.2.2.2
    exact ⟨t,ht,l,y,Or.inl i⟩
  exact ⟨t,ht,l.trans (le_abs_self _),y,Or.inr l⟩

theorem qualify (P : Density T) (h : A ∈ selected P S₀ R d p n)
    (k : ∀ z, 0 < W.θ z → z ∈ K) (ht : b ∈ Icc 0 T)
    (i : 0 < W.θ (pre P A.1 A.2.1) ∨ A.1.1 ≤ b)
    (l : d/2 ≤ |b-A.1.1|) (y : observe A b ∈ hit P (2*p)) :
    pack (observe A b) ∈ trial P K R (d/2) (2*p) := by
  obtain ⟨⟨⟨ha,u,u',_⟩,x,v,w,hv,hw,ch,i₁,i₂⟩,_⟩ := h
  have e : A.2 ∈ closedBall (0:Pair) R := mem_closedBall_zero_iff.mpr (max_le u u')
  have f : pack (observe A b) ∈ box T R := ⟨ha,⟨mem_closedBall_zero_iff.mpr x,e⟩,ht⟩
  refine ⟨⟨⟨f,?_⟩,l⟩,?_⟩
  · rcases i with i|i
    · exact Or.inl (k _ i)
    have pos := half_pos (S₀.pos n)
    exact Or.inr ⟨i,(v,w),mem_closedBall_zero_iff.mpr (max_le hv hw),ch,
      k _ (pos.trans_le i₁),k _ (pos.trans_le i₂)⟩
  change ‖pos P (A.1,b) A.2.1 - pos P (A.1,b) A.2.2‖ ≤ _
  rw [← dist_eq_norm]; exact y

theorem duration_estimate (P : Density T) (ht : 0 ≤ T) (m : IsClosed K)
    (k : ∀ z, 0 < W.θ z → z ∈ K) (hr : 0 < R) (hd : 0 < d) (hp : 0 < p)
    (hu : p ≤ 1) (S₀ : Threshold W μ) (n : ℕ) :
    duration P R d * p * (seeds T R).real (selected P S₀ R d p n) ≤
      (tests T R (d/2)).real (pack ⁻¹' trial P K R (d/2) (2*p)) := by
  have m' := pack_volume.measurable (trial_compact P m R (d/2) (2*p)).measurableSet
  have g := duration_pos P ht hr hd
  have l := (mul_le_of_le_one_right g.le hu).trans (min_le_left ..)
  apply duration_bound m' (mul_nonneg g.le hp.le)
  intro A h
  obtain ⟨t,j,m₁,y,z⟩ := witness P h
  obtain ⟨ha,hv,hw,_⟩ := h.1.1
  obtain ⟨r,s,a,b,q,i⟩ := inward_interval ha j m₁ l
  refine ⟨r,s,a,b,q,?_⟩
  intro u hu
  have h₀ := Icc_subset_Icc a b hu
  obtain ⟨lag,v⟩ := i u hu
  refine ⟨lag,qualify P h k h₀ (z.imp_right fun t' => ?_) lag ?_⟩
  · linarith [le_abs_self (t-u),neg_le_abs (u-t)]
  apply persist P ha j h₀ hv hw y
  have := P.m_nonneg
  have w : 0 ≤ 2*(R+P.M*T) := by positivity
  have t₀ := (le_div_iff₀ (by positivity : 0 < 1+2*(R+P.M*T))).mp
    (show duration P R d ≤ 1/(1+2*(R+P.M*T)) from min_le_right ..)
  have e : 2*(R+P.M*T) * duration P R d ≤ 1 := by linarith
  apply (mul_le_mul_of_nonneg_left v w).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hp.le e

end
end CoulombR12.ElasticRank
