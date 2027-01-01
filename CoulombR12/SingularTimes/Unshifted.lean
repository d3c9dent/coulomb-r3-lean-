import CoulombR12.SingularTimes.Translated
import CoulombR12.Exceptional.Derivative
import CoulombR12.Returns.TwoTime

/-! Ordinary and forced characteristics, as special cases of the estimates on translated legs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SingularTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped RealInnerProductSpace Interval
open Singular (Mat sigma basis)
variable {a b c d q r s t L H C K T δ : ℝ} {x y u v : R3} {J E : Set ℝ}
  {B V : ℝ → Mat}
set_option synthInstance.maxSize 8192

open Returns Exceptional
attribute [local irreducible] Density.move

lemma Estimates.congr (h : Estimates B a b δ K) (e : EqOn B V (Icc a b)) :
    Estimates V a b δ K := by
  intro J sub w r p
  have d : Bad B J r = Bad V J r := by
    ext z
    exact and_congr_right fun m => by rw [e (sub m)]
  rw [←d]
  obtain ⟨a₁,b₁⟩ := h J sub w r p
  refine ⟨?_,b₁⟩
  intro t i s j
  rw [←e (sub i),←e (sub j)]
  exact a₁ t i s j

def single (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T) (x : R3) :
    RoughActualCut (Window.canonical P) 0 T :=
  ⟨a,ha,(x,0),a,ha,0,fun _ => 0,integrableOn_zero,H.g,H.int,0,fun _ => 0,integrableOn_zero⟩

lemma single_response (P : Density T) (H : Force T) (ha : a ∈ Icc 0 T)
    (x v : R3) (ht : t ∈ Icc 0 T) :
    response (single P H ha x) v t = velocityBlock P H a t x v := by
  have e (u : R3) : (single P H ha x).bridgePhase u = (x,u) := by
    change ((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).atPhase
      (x,0+u) a + 0 = _
    rw [((Window.canonical P).flow ha (g:=fun _ => 0) integrableOn_zero).initial ha,
      add_zero,zero_add]
  unfold response velocityBlock RoughActualCut.parent
  simp only [e,H.go_eq P ha ht]
  rfl

theorem unshifted (P : Density T) :
    ∃ δ K, 0 < δ ∧ 0 < K ∧ ∀ a ∈ Icc 0 T, ∀ (x v : R3),
      (∀ H : Force T, Estimates (fun t => velocityBlock P H a t x v) 0 T δ K) ∧
      Estimates (fun t => blockB P a t (x,v)) 0 T δ K := by
  obtain ⟨δ,K,dp,kp,h⟩ := translated (F:=Window.canonical P)
    (a:=0) (b:=T) (fun r _ => Local.canonical_sym P r)
  refine ⟨δ,K,dp,kp,?_⟩
  intro a ha x v
  have g (H : Force T) : Estimates (fun t => velocityBlock P H a t x v) 0 T δ K :=
    (h (single P H ha x) v).congr (fun _ ht => single_response _ H ha x v ht)
  exact ⟨g,(g 0).congr (fun _ ht => (blockB_eq P ha ht x v).symm)⟩

end
end CoulombR12.SingularTimes
