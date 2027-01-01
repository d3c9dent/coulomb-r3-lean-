import CoulombR12.DominantDetails.Actual

/-! Keep the physical two-edge exponent deltaStar until the final addition of the radius and the external primitive. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DominantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open LargeDeflection
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

open Asymptotics

theorem adjacent (physical : Graph.Physical w F.base A P)
    (b : Tight P.N η e.initialScale (primary e) (Marks.weight e T A.Tbar A.A)) :
    Marks.low e T A.Tbar A.A (w.p.deltaStar+η) := by
  intro j adj
  have z := b.2.2.2.2.2.2.1
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN (1-η))
  apply le_trans (mul_le_mul_of_nonneg_right z measureReal_nonneg)
  apply le_trans (physical.pairs e j adj)
  rw [←Real.rpow_add P.hN]
  exact le_of_eq (by congr 1;ring)

theorem radius (np : 0 < N) (fast : N^(-η) ≤ Q) :
    Passages.radius N Q ≤ N^(-(1/2:ℝ)+η/2) := by
  have qp := (Real.rpow_pos_of_pos np _).trans_le fast
  apply le_of_sq_le_sq _ (by positivity)
  rw [Passages.radius_sq np qp,←Real.rpow_mul_natCast np.le]
  refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left fast np.le)).trans ?_
  rw [mul_comm,←Real.rpow_add_one np.ne',←Real.rpow_neg np.le]
  exact le_of_eq (by congr 1;push_cast;ring)

def rate (B : VlasovBackground) (w : Coordinates.Range) (τ η N : ℝ) :=
  (1+Marks.constant B w.β)*N^(-(1/2:ℝ)+w.p.deltaStar/2+τ+η/2)

theorem error (physical : Graph.Physical w F.base A P)
    (control : ForceGap.Control F.base w A τ P)
    (nn : 1 ≤ P.N) (tp : 0 ≤ τ) (ep : 0 ≤ η)
    (b : Tight P.N η e.initialScale (primary e) (Marks.weight e T A.Tbar A.A)) :
    Passages.radius P.N e.initialScale + signal F.base e P.t₁ ≤
      rate F.base w τ η P.N := by
  have p := w.p.hdelta_pos
  have o := control.external e (w.p.deltaStar+η) (by linarith) (adjacent physical b)
  unfold rate
  rw [add_mul,one_mul]
  apply add_le_add ((radius P.hN b.1).trans
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith)))
  apply o.trans
  unfold Marks.raw
  exact le_of_eq (by congr 2;ring)

theorem negligible (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (small : w.p.deltaStar/2+τ+η/2 < 1/2) :
    (fun n : ℕ => rate F.base w τ η n) =o[atTop] S.s := by
  apply isLittleO_iff.mpr
  intro c cp
  let C := 1+Marks.constant F.base w.β
  have Cp : 0 < C := by unfold C;positivity [Marks.const_pos F.base w.β]
  filter_upwards [S.beats (by norm_num : (0:ℝ) ≤ 1)
    (sub_pos.mpr small) (c⁻¹*C)] with n u
  rw [Real.rpow_one,neg_sub,show w.p.deltaStar/2+τ+η/2-1/2 =
    -(1/2:ℝ)+w.p.deltaStar/2+τ+η/2 by ring,mul_assoc] at u
  rw [Real.norm_of_nonneg (by unfold rate;positivity [Marks.const_pos F.base w.β]),
    Real.norm_of_nonneg (S.pos n).le]
  exact (inv_mul_le_iff₀ cp).mp u

end
end CoulombR12.DominantDetails
