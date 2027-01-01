import CoulombR12.Encounters.Hard
import CoulombR12.Mixed.Width
import CoulombR12.Mixed.Both

/-! Full-prefix masses control the width integral on the common subinterval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Encounters
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background Passages Passages.Individual
open scoped RealInnerProductSpace Interval
variable {N : ℕ} {P : GroupSystem N} {i j : Fin N} {T s a b ε c D M : ℝ}
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

open Passages.Angles Passages.Marks Passages.Mixed
variable {β γ A C Tbar ψ K b₀ : ℝ} {B : VlasovBackground} {d : Calibration B}
  {p : LocalTestParams} {Λ : Finset ℝ}

open CoulombR3.Section2.Repeat
lemma logarithm (F : Profile P i j) {Θ : ℝ} (tp : 0 < Θ) (n : 3 ≤ P.N)
    (st : P.t₁ ≤ 1) (h : pulseTheta P.N F.p F.Q ≤ Θ) :
    Real.log (1+F.Q*P.t₁/F.p) ≤ (1+Θ) * Real.log P.N := by
  have q := F.hQ
  have np := P.hN
  have z := F.p_pos
  have b := F.law.time
  have y : F.Q * P.t₁ ≤ 1 := (mul_le_of_le_one_right q.le st).trans F.hQ1
  have m : F.Q*P.t₁/F.p ≤ Θ * P.N := by
    rw [pulseTheta,div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ z]
    refine y.trans (h.trans ?_)
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity)
      (by simpa using pow_le_pow_left₀ q.le F.hQ1 2)
  have e := Real.log_le_log (by positivity : 0 < 1 + F.Q*P.t₁/F.p)
    (show 1 + F.Q*P.t₁/F.p ≤ (1+Θ)*P.N by linarith)
  rw [Real.log_mul (by positivity) np.ne'] at e
  linarith only [e,Real.log_le_sub_one_of_pos (show 0 < 1+Θ by positivity),
    mul_le_mul_of_nonneg_left (one_lt_log_of_three_le n).le tp.le]

lemma together {L w v : ℝ} (l : 0 ≤ L) :
    Real.sqrt (L/D) * Real.sqrt (w * (L*v)) = L * Real.sqrt (w*v) / Real.sqrt D := by
  rw [Real.sqrt_div l,show w*(L*v) = L*(w*v) by ring,Real.sqrt_mul l,div_mul_eq_mul_div,
    ←mul_assoc,Real.mul_self_sqrt l]

/-- The logarithmic factor in (eq:widthmix) can be bounded by log² N
using the upper bound on the deflection. -/
theorem widthmix {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {B : VlasovBackground} {S : CharacteristicSample B N Ω} {outcome : Ω} {s : ℝ}
    {P Q : GroupSystem N} (hP : IsPhysicalSystem B S outcome s P)
    {β A₀ K : ℝ} (hN3 : 3 ≤ N) (hA : 0 < A₀) (hk : 0 ≤ K)
    {G : SimpleGraph (Fin N)}
    (hg : ∀ U : Finset (Fin N), IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (e : LocalEdge P) (f : LocalEdge Q) (F : Profile Q f.left f.right)
    (heq : Q.N = P.N) (ht : Q.t₁ ≤ B.T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ min P.t₁ Q.t₁)
    {Θ : ℝ} (tp : 0 < Θ) (cap : pulseTheta Q.N F.p F.Q ≤ Θ)
    (main : ∀ t ∈ Icc a b, |t-F.tau| ≤ F.lag) :
    let H := bulkTraceConst B β
    let D := min ((4 * F.C ^ 2 * F.Cq ^ 2)⁻¹) (((8 * F.C ^ 3) * F.qFactor)⁻¹)
    let w := Q.totalWeight f.left f.right B.T A₀
    let v := P.totalWeight e.left e.right B.T A₀
    (∫ t in a..b, (1 + |t-F.tau| / F.h) *
        secantKernel K P.N (Repeat.radius f t) (Repeat.radius e t)) ≤
      (K * (H+1) / F.c * (1 + 2*(1+Θ)/F.c) * A₀ / Real.sqrt D) *
        Real.log P.N ^ 2 * Real.sqrt (w*v) := by
  intro H D w v
  let L := A₀ * Real.log P.N
  have hn : 3 ≤ P.N := by rw [hP.2.2.2.2.1]; exact_mod_cast hN3
  have l := log_pos_of_three_le hn
  have r : 0 < L := mul_pos hA l
  have k : 0 < H := bulkTraceConst_pos _ _
  have u := F.hc
  have b := logarithm F tp (heq.symm ▸ hn) (ht.trans B.hT_le_one) cap
  rw [heq] at b
  have x : 1 + 2 * Real.log (1 + F.Q * Q.t₁ / F.p) / F.c ≤
      (1+2*(1+Θ)/F.c)*Real.log P.N := by
    have a := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b
      (by norm_num : (0:ℝ) ≤ 2)) u.le
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    exact add_le_add (one_lt_log_of_three_le hn).le (a.trans_eq (by ring))
  refine (mixed_width_physical hP hN3 hA hk hg e f F heq ht ha hab hb main).trans ?_
  rw [mul_assoc _ (Real.sqrt _),together r.le]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left x
    (by positivity : 0 ≤ K*(H+1)/F.c)) (by positivity)).trans_eq ?_
  unfold L H D w v
  ring

end
end CoulombR12.Encounters
