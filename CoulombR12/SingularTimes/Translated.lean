import CoulombR12.SingularTimes.Times
import CoulombR12.SingularTimes.Increment

/-! Uniform bad-time estimates for actual velocity derivatives, simultaneously over initial data, translated phases, prescribed forces and time orders. -/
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

variable {F : RoughSpatialField}

/-- Both derivatives are those of the actual endpoint as a function of
the input velocity. The same constants work for all cuts. -/
theorem actual (sym : ∀ r ∈ Icc a b, ∀ z x y, ⟪F.spatial r z x,y⟫ = ⟪x,F.spatial r z y⟫)
    (k : RoughActualCut F a b) (v : R3) :
    let A := max 1 F.lip
    let D := Real.exp (A*(b-a)) ^ 2
    Leg (response k v) (speed k v) a b D⁻¹ D (A*D) := by
  obtain ⟨M,P,_,cp,d,_⟩ := k.parent_variational v
  have e (t) (ht : t ∈ Icc a b) :
      HasFDerivAt (fun u => (k.parent u t).1) (response k v t) v ∧
      HasFDerivAt (fun u => (k.parent u t).2) (speed k v t) v :=
    ⟨(d t ht).1.differentiableAt.hasFDerivAt,(d t ht).2.differentiableAt.hasFDerivAt⟩
  obtain ⟨up,lip,lb,symm⟩ := k.parent_response_bounds v sym _ _ e
  refine ⟨by positivity,by positivity,by positivity,fun t m => (up t m).2,lb,symm,
    fun s i t j => (lip s i t j).2,?_,fun _ i _ j x => increment k v e i j x⟩
  exact cp.congr (fun t ht => (d t ht).2.fderiv)

def Estimates (B : ℝ → Mat) (a b δ K : ℝ) : Prop :=
  ∀ J ⊆ Icc a b, (∀ t ∈ J, ∀ s ∈ J, |t-s| ≤ δ) → ∀ r : ℝ, 0 ≤ r →
    (∀ t ∈ J, ∀ s ∈ J, sigma (B t) 1 ≤ r → sigma (B s) 1 ≤ r → |t-s| ≤ K*r) ∧
    Three (Bad B J r) (K*r) ∧ volume (Bad B J r) ≤ ENNReal.ofReal (6*(K*r))

theorem translated (sym : ∀ r ∈ Icc a b, ∀ z x y, ⟪F.spatial r z x,y⟫ = ⟪x,F.spatial r z y⟫) :
    ∃ δ K, 0 < δ ∧ 0 < K ∧ ∀ (k : RoughActualCut F a b) (v : R3),
      Estimates (response k v) a b δ K := by
  let A := max 1 F.lip
  let D := Real.exp (A*(b-a)) ^ 2
  have ap : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have dp : 0 < D := by unfold D;positivity
  obtain ⟨δ,K,q,g⟩ := constants (inv_pos.mpr dp) dp.le (mul_nonneg ap.le dp.le)
  refine ⟨δ,K,g.dp,g.kp,?_⟩
  intro k v J sub short r rn
  have leg := actual sym k v
  exact ⟨fun t i s j u w => leg.diameter g (sub i) (sub j) u w (short t i s j),
    leg.cover g sub short r,leg.length g sub short rn⟩

end
end CoulombR12.SingularTimes
