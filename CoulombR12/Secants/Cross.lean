import CoulombR12.Secants.Order

/-! The two-velocity square and cross terms use a common observation time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Secants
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
open Shooting
open Exceptional (global_taylor Taylor Taylor_nn dPos dPos_deriv)
open Returns
variable {α p q R : ℝ} {h : PhasePoint}

variable {K : Set PhasePoint} {C : ℝ} {A : Set Test}
open Returns.Overlap (Family common common_meas)
open CoulombR12.Units (tests_domain domain_meas)

def family (P : Density T) (m : IsClosed K) (w : R3) (ε : ℝ) : Family Observation where
  domain := {a | pre P a.1.1 a.2 ∈ K ∧ a.2 ∈ ball w (ε/2)}
  measurable := (m.preimage (pre_cont P continuous_fst.fst continuous_snd)).measurableSet.inter
    (measurable_snd measurableSet_ball)
  target a := pos P a.1 a.2
  map := (pos_cont P continuous_fst continuous_snd).measurable

lemma diagonal (P : Density T) (m : IsClosed K) (w : R3) (_ep : 0 < ε)
    (hp : 0 < p) (c : 0 ≤ C)
    (h : ∀ a ∈ Icc 0 T, ∀ x v : R3, ‖((x,v):PhasePoint)‖ ≤ R → pre P (a,x) v ∈ K →
      volume.real (localHit P a x v d p ε) ≤ C * cost p) :
    (tests T R d).real (common (family P m w ε) (family P m w ε) p) ≤
      volume.real (bases T R) * (C * cost p) := by
  apply ordered d (common_meas ..)
  rintro ⟨⟨a,x⟩,v⟩ ⟨⟨ha,hx⟩,hv⟩
  have z : ‖((x,v):PhasePoint)‖ ≤ R := max_le
    (mem_ball_zero_iff.mp hx).le (mem_ball_zero_iff.mp hv).le
  by_cases k : pre P (a,x) v ∈ K
  · apply le_trans _ (h a ha x v z k)
    apply measureReal_mono _ (compact_hit ..).measure_lt_top.ne
    rintro ⟨u,b⟩ ⟨⟨i,⟨_,j⟩,_,l⟩,⟨g,_,hb⟩,_⟩
    refine ⟨⟨hb,g,?_⟩,?_,hb⟩
    · rw [dist_comm]; exact i
    · rw [mem_closedBall]
      have n := dist_triangle_right u v w
      exact n.trans (by linarith [show dist v w < ε/2 from j,show dist u w < ε/2 from l])
  · apply le_trans _ (mul_nonneg c (cost_nn hp.le))
    apply le_of_eq
    refine Eq.trans (congrArg volume.real (eq_empty_of_forall_notMem ?_)) measureReal_empty
    intro y hy
    exact k hy.1.2.1.1

theorem cross (P : Density T) (m : IsClosed K) (ep : 0 < ε)
    (hp : 0 < p) (c : 0 ≤ C) (u w : R3)
    (h : ∀ a ∈ Icc 0 T, ∀ x v : R3, ‖((x,v):PhasePoint)‖ ≤ R → pre P (a,x) v ∈ K →
      volume.real (localHit P a x v d (4*p) ε) ≤ C * cost (4*p)) :
    (tests T R d).real (common (family P m u ε) (family P m w ε) p) ≤
      8 * (volume.real (bases T R) * (C * cost (4*p))) := by
  have t := Overlap.integrated (family P m u ε) (family P m w ε) R p (away T R d)
    hp (show (0:ℝ) ≤ 1 by norm_num)
  rw [one_pow,one_mul,mul_one] at t
  have l := diagonal P m u ep (by positivity) c h
  have j := diagonal P m w ep (by positivity) c h
  unfold tests at *
  linarith only [l,j,t]

end
end CoulombR12.Secants
