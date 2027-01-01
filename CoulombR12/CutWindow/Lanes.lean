import CoulombR12.CutWindow.Ball

/-! Combine the fast and large-position parts of a separated measurement. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutWindow
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Passages.Angles
open CoulombR3.Section3 CoulombR3.Section2.Background
open TreeVolume (pre free bridge bridgeScale bridgeReach spanR infR boundsR)
open RelativeDate (width scale)
open KeplerVolume (Sample)
open Coordinates.Range (Branch)
open Volume (paired tagged laws)
open FirstEquality (power power_plus power_le)
attribute [local irreducible] Density.move
variable {n : ℕ} {N T a c R p q Q v τ C d L M : ℝ} {z : PhasePoint} {u : RoughPin}
    {B : VlasovBackground} {F : FlowData a T} {A : Graph.Settings}
    {w : Coordinates.Range} {cal : Calibration B} {H : Full n}
    {br : Branch H} {j : TreeVolume.Ed br} {J : Set (Sym2 (Fin n))}
    {sh : Volume.Shell br} {Y : Set Sample} {K : ℝ≥0∞}
    {W : Returns.Weights} {S : Returns.Threshold W (Initial.law F.extended)}
    {U : Returns.Force T} {o : Bool}
open Returns (Force growth growth_one growth_pos)
open scoped Interval
open PinMoment (pin)
attribute [local irreducible] Force.go
variable {P : Density T} {s t r b : ℝ} {x y : PhasePoint}
    {V : Force T} {ve : R3} {D : ℝ}
    (st : s ∈ Icc 0 T) (tt : t ∈ Icc 0 T)
    (qp : 0 < q) (rp : 0 < r) (rq : r ≤ q)

variable {E : Set RoughPin} (vp : 0 ≤ v) (vl : v ≤ 1/18)
    (off : ¬tagged J br j) (out : ¬paired br j)
    (li : PinRate.Light w B A n τ)
variable {cal₀ : Calibration F.base} (bd : Budget F w A n τ)
    (tiny : (U.cost+V.cost)*growth F.toDensity ≤ q/8)
    (hit : ∀ u ∈ E, Close F.toDensity U V x y r u)
    (sep : ∀ u ∈ E, q ≤ ‖(pre u).2‖)

include qp rp bd vp vl off out tiny in
lemma fast (sh : Volume.Shell br) (fit : 8*r ≤ q) :
    laws w cal₀ A v sh J j (lane F.toDensity U V x y r q) ≤
      ENNReal.ofReal ((n:ℝ)^τ*(r^4/q^2)) := by
  rw [Volume.price_eq _ _ _ _ _ _ _ out,ite_eq_right off,one_smul]
  obtain ⟨C,k,a⟩ := bd.near
  obtain ⟨μ,i,h⟩ := (bd.fees.control br vp vl j).dom
  refine (h _).trans ?_
  rw [smul_apply,smul_eq_mul]
  refine (mul_le_mul_right (price (x:=x) (y:=y) qp rp tiny k fit
    (Volume.extent_pos ..) μ) _).trans ?_
  have l := Real.log_nonneg (by linarith [bd.li.nn] : 1 ≤ (n:ℝ))
  have c : 0 ≤ Volume.constant w F.base A := zero_le_one.trans (le_max_left ..)
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ r^4/q^2))
  unfold ordinary
  exact le_of_eq (by ring)

include qp rp bd vp vl off out tiny hit sep in
lemma high (sh : Volume.Shell br) (fit : 8*r ≤ q) :
    laws w cal₀ A v sh J j E ≤
      ENNReal.ofReal ((n:ℝ)^(3*τ)*(r^4/q^2)) := by
  let G := {u ∈ E | q ≤ ‖(pre u).2.1‖}
  have m : E ⊆ lane F.toDensity U V x y r q ∪ G := by
    intro u h
    have a := sep u h
    rw [Prod.norm_def] at a
    rcases le_total ‖(pre u).2.1‖ ‖(pre u).2.2‖ with z|z
    · exact .inl ⟨hit u h,by rwa [max_eq_right z] at a,z⟩
    exact .inr ⟨h,by rwa [max_eq_left z] at a⟩
  have a := fast (cal₀:=cal₀) (x:=x) (y:=y) qp rp vp vl off out bd tiny sh fit
  have b := far (cal:=cal₀) (P:=F.toDensity) (E:=G) qp rp (by linarith) vp off out bd.li
    sh F.hT (fun u h => ⟨hit u h.1,h.2⟩)
  refine ((measure_mono m).trans (measure_union_le ..)).trans ((add_le_add a b).trans ?_)
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have f := bd.add
  have nn : 0 ≤ (n:ℝ) := by positivity
  rw [mul_comm (3:ℝ) τ,Real.rpow_mul nn,Real.rpow_ofNat,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (b:=(n:ℝ)^τ+((n:ℝ)^τ)^2) (add_le_add le_rfl ?_) ?_
  · rw [sq ((n:ℝ)^τ)]
    exact mul_le_mul_of_nonneg_left bd.far (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right f (sq_nonneg ((n:ℝ)^τ))]

end
end CoulombR12.CutWindow
