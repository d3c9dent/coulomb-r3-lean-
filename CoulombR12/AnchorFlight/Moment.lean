import CoulombR12.AnchorFlight.Peak
import CoulombR12.Passages.Tail

/-! The first moment about the actual nonnegative initialization time, including the secondary peak. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.AnchorFlight
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval ContDiff
open SimpleGraph CoulombR3.Section1 CoulombR3.Section3
open CoulombR3.Section2.Particles Section2.Sync Diagonal Orbit Coordinates PinMoment
open TreeVolume TreeVolume.Kick
open Passages (Profile)
open Passages.Angles (Calibration)
open Anchor
open Restoration (R Rp single edgeX one_cont)
variable {n m k : ℕ} {P : GroupSystem n} {B : CoulombR12.IntervalBackground}
  {w : Coordinates.Range} {cal : Calibration B.toVlasovBackground}
  {e : LocalEdge P} {F : Profile P e.left e.right}
  {i j : Fin n} {N M Y Z C H A D L κ ξ ψ ν ρ η μ χ δ σ ε Q W S u s t : ℝ}
  {x y : Pair} {z z' : PhasePoint}
  {V I : Type} {G : SimpleGraph V}

lemma Peak.cubic_moment (h : Peak cal e F M δ s) :
    (∫ t in Icc 0 P.t₁, |t-s| * cubic e t) ≤
      ((cal.c^3)⁻¹*cal.theta + B.T*cal.K3) + (1+M*cal.theta)*cal.K3 := by
  have central : (∫ t in Icc 0 P.t₁, |t-F.tau| * cubic e t) ≤
      (cal.c^3)⁻¹*cal.theta + B.T*cal.K3 := by
    have p := F.law.moment
    simp only [div_eq_mul_inv] at p
    refine p.trans ?_
    change (F.c^3)⁻¹*pulseTheta P.N F.p F.Q + F.stop * F.K₃ * F.ss ≤ _
    rw [h.c,h.stop,h.k3]
    exact add_le_add (mul_le_mul_of_nonneg_left h.deflection (by positivity [cal.cp]))
      (mul_le_of_le_one_right (by positivity [cal.pos3,B.hT]) h.second)
  have tot : (∫ t in Icc 0 P.t₁, cubic e t) ≤ cal.K3 * F.Dscale := by
    rw [←h.k3]
    exact F.D_int_eq.ge.trans F.D_int_upper
  have mg (a : ℝ) : IntegrableOn (fun t => |t-a| * cubic e t) (Icc 0 P.t₁) :=
    ((continuousOn_id.sub continuousOn_const).abs.mul F.cubic_cont).integrableOn_Icc
  have y : IntegrableOn (fun t => |s-F.tau| * cubic e t) (Icc 0 P.t₁) :=
    F.cubic_integrable.const_mul _
  refine (setIntegral_mono_on (mg s) ((mg F.tau).add y) measurableSet_Icc ?_).trans ?_
  · intro t ht
    simp only [Pi.add_apply]
    rw [←add_mul,abs_sub_comm s]
    exact mul_le_mul_of_nonneg_right (abs_sub_le t F.tau s) (F.cubic_nonneg _ ht)
  simp only [Pi.add_apply]
  rw [integral_add (mg F.tau) y,integral_const_mul]
  refine add_le_add central ((mul_le_mul_of_nonneg_left tot (abs_nonneg _)).trans ?_)
  rw [mul_comm cal.K3,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h.weak cal.pos3.le

lemma Peak.moment (h : Peak cal e F M δ s) (ht : t ∈ Icc 0 P.t₁) :
    (∫ u in uIcc s t, |u-s| * curveOnInterval B e u) ≤ cost cal M := by
  have q := curve_costOnInterval (g:=fun t => |t-s|) h.fit F.h0 e (continuousOn_id.sub continuousOn_const).abs
    (fun t m => ⟨abs_nonneg _,durationOnInterval (Icc_subset_Icc_right h.fit h.date)
      (Icc_subset_Icc_right h.fit m)⟩) h.date ht
  exact q.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.cubic_moment (by norm_num)))

end
end CoulombR12.AnchorFlight
