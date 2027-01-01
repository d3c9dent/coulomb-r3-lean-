import CoulombR12.Endpoint.Largest
import CoulombR12.Slices.Near

/-! One-direction charts and a diameter-sensitive bound on each return fibre. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Endpoint
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open Exceptional (blockB axis axis_norm)
open Shooting (speed rank)
open Directional (constant Nonnegative)
open Variation (X scale constantD)
attribute [local irreducible] Density.J Directional.m
set_option synthInstance.maxSize 8192

abbrev Param := Times × PhasePoint

def imageDiff (P : Density T) (y : Param × R3) :=
  X P y.1.1.1 y.1.1.2 y.1.2.1 y.2 - X P y.1.1.1 y.1.1.2 y.1.2.1 y.1.2.2

def slope (P : Density T) (y : Param × R3) :=
  blockB P y.1.1.1 y.1.1.2 (y.1.2.1,y.2)

theorem charts (q : Nonnegative P T) (ht : 0 ≤ T) (R : ℝ) (hd : 0 < d) :
    Slices.Charts 1 (boxes T R d) univ (imageDiff P) (boxes T R d ×ˢ closedBall 0 R) := by
  have k : IsCompact (boxes T R d) :=
    (timeCompact T d).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  apply Slices.charts (J:=slope P) (convex_univ) (k.prod (isCompact_closedBall ..))
  · intro s hs y _
    exact ((Variation.derivative P hs.1.1.1 hs.1.1.2 s.2.1 y).sub_const
      (X P s.1.1 s.1.2 s.2.1 s.2.2)).hasFDerivWithinAt
  · have c : Continuous (slope P) :=
      Variation.cont_block P ht continuous_fst.fst.fst continuous_fst.fst.snd
        (continuous_fst.snd.fst.prodMk continuous_snd)
    exact fun _ _ => c.continuousWithinAt
  intro u hu
  exact positive_rank q hu.1.1.1.1 hu.1.1.1.2
    (sub_ne_zero.mp (abs_pos.mp (hd.trans_le hu.1.1.2))) _

def Slice (P : Density T) (R d C : ℝ) :=
  ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, d ≤ |b-a| →
    ∀ x v : R3, ‖x‖ ≤ R → ‖v‖ ≤ R → ∀ p r : ℝ, 0 ≤ p → 0 < r →
    ∀ (z : R3) (H : Set R3), MeasurableSet H → H ⊆ closedBall z r →
      (∀ w ∈ H, ‖w‖ ≤ R ∧ dist (X P a b x v) (X P a b x w) ≤ p) →
      volume.real H ≤ C*r^2*p

theorem sliced (q : Nonnegative P T) (ht : 0 ≤ T) (R : ℝ) (hd : 0 < d) :
    ∃ C, 0 ≤ C ∧ Slice P R d C := by
  obtain ⟨G,_,k,C,c,h⟩ := charts q ht R hd
  refine ⟨C,c,?_⟩
  intro a ha b hb l x v i j p r hp hr z H hm u q₀
  have e : ((a,b),x,v) ∈ boxes T R d :=
    ⟨⟨⟨ha,hb⟩,l⟩,mem_closedBall_zero_iff.mpr i,mem_closedBall_zero_iff.mpr j⟩
  have g := h _ e p r hp hr.le z H hm u (fun w hw => by
    obtain ⟨m,n⟩ := q₀ w hw
    refine ⟨trivial,k ⟨e,mem_closedBall_zero_iff.mpr m⟩,?_⟩
    rw [imageDiff,← dist_eq_norm,dist_comm]
    exact n)
  rw [show Module.finrank ℝ R3 = 3 by simp [R3],pow_one,pow_one] at g
  apply le_of_mul_le_mul_left _ hr
  linarith only [g]

end
end CoulombR12.Endpoint
