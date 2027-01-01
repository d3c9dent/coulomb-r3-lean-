import CoulombR12.Passages.Energy

/-! The exact energy integrand is integrable for arbitrary prescribed L¹ field along the pair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PassageDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval RealInnerProductSpace
open Passages
variable {P : IsolatedPair} {B : Bounds} {a b t s q x y p c d Q M L T : ℝ}
set_option synthInstance.maxSize 8192

def rate (P : IsolatedPair) (t : ℝ) :=
  ⟪P.u t,P.E t⟫ - (2/P.N)*⟪P.g t,coulombK (P.y t)⟫ + 2*⟪P.y t,P.v t⟫

lemma g_cont (P : IsolatedPair) : ContinuousOn P.g (Icc 0 P.s) := by
  refine (P.hv_cont.sub P.hu_cont).congr (fun t ht => ?_)
  rw [Pi.sub_apply,P.hv_eq t ht,add_sub_cancel_left]

lemma rate_int (P : IsolatedPair) : IntervalIntegrable (rate P) volume 0 P.s := by
  have first : IntervalIntegrable (fun t => ⟪P.u t,P.E t⟫) volume 0 P.s := by
    have e : (fun t => ⟪P.u t,P.E t⟫) = fun t =>
        P.u t 0*P.E t 0 + P.u t 1*P.E t 1 + P.u t 2*P.E t 2 := by
      funext t
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,Fin.sum_univ_three,mul_comm]
    have h (i : Fin 3) : IntervalIntegrable (fun t => P.u t i * P.E t i) volume 0 P.s := by
      have u : ContinuousOn P.u (uIcc 0 P.s) := by rw [uIcc_of_le P.hs];exact P.hu_cont
      exact (intervalIntegrable_coord P.hs P.hE_int i).continuousOn_mul
        ((EuclideanSpace.proj i).continuous.comp_continuousOn u)
    rw [e]
    exact ((h 0).add (h 1)).add (h 2)
  have second : ContinuousOn (fun t => (2/P.N)*⟪P.g t,coulombK (P.y t)⟫) (Icc 0 P.s) :=
    continuousOn_const.mul (ContinuousOn.inner (𝕜:=ℝ) (g_cont P) P.coulombK_y_cont)
  have third : ContinuousOn (fun t => 2*⟪P.y t,P.v t⟫) (Icc 0 P.s) :=
    continuousOn_const.mul (ContinuousOn.inner (𝕜:=ℝ) P.hy_cont P.hv_cont)
  exact (first.sub (second.intervalIntegrable_of_Icc P.hs)).add
    (third.intervalIntegrable_of_Icc P.hs)

end
end CoulombR12.PassageDetails
