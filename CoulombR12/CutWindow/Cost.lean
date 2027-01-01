import CoulombR12.CutWindow.Span

/-! Measure the time support and the inverse-speed density on each transverse velocity ball. -/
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

variable (short : |t-s| ≤ step P)
    (impulse : (U.cost+V.cost)*growth P ≤ q/8)

def lane (P : Density T) (U V : Force T) (x y : PhasePoint) (r q : ℝ) :=
  {u | Near P U V x y r q u}

lemma known : MeasurableSet (lane P U V x y r q) := by
  have a (W : Force T) (z : PhasePoint) :
      Continuous fun u : RoughPin => W.go P 0 (pin u.1) z :=
    W.continuous_go _ continuous_const (continuous_fst.max continuous_const) continuous_const
  have h : Continuous fun u : RoughPin => gap P U V x y (pin u.1) := (a U x).sub (a V y)
  have p : Continuous pre := by unfold pre;fun_prop
  exact (((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (p.snd.dist h).measurable measurable_const))).inter
      ((measurableSet_le measurable_const measurable_snd.snd.norm).inter
        (measurableSet_le p.snd.fst.measurable.norm measurable_snd.snd.norm)))

include qp rp in
lemma slice (t : ℝ) (ve : R3) (R : ℝ) :
    roughPinVelocityLaw R {a | (t,ve,a) ∈ lane P U V x y r q} ≤
      ENNReal.ofReal (q⁻¹ * (unitBallVolumeR3 * r^3)) := by
  let E : Set R3 := {a | (t,ve,a) ∈ lane P U V x y r q}
  have h : E ⊆ closedBall (gap P U V x y (pin t)).2 r := by
    intro a e
    rw [mem_closedBall,dist_eq_norm]
    exact (close e).2
  unfold roughPinVelocityLaw
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ q⁻¹),←TreeVolume.ball_vol
    (gap P U V x y (pin t)).2 rp.le]
  refine (PinDensity.dominated (U:=E) (by fun_prop) ?_).trans
    (mul_le_mul_right ((Measure.restrict_le_self (s:=closedBall 0 R) E).trans
      (measure_mono h)) _)
  intro a e
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ qp e.2.1)

include qp rp impulse in
lemma duration (k : Packing P C) (a : 8*r ≤ q) (ve : R3) :
    volume {t | ∃ u, (t,ve,u) ∈ lane P U V x y r q} ≤ ENNReal.ofReal (C*(8*r/q)) := by
  apply k.2 _ _ (by positivity)
  · rintro t ⟨u,h⟩
    exact ⟨h.1.1,h.1.2.1⟩
  · rintro s ⟨u,h⟩ t ⟨v,g⟩ ns nt
    exact prior qp a h g ns nt
  rintro s ⟨u,h⟩ t ⟨v,g⟩ ns nt l
  refine (forward ⟨ns,h.1.2.1⟩ ⟨nt,g.1.2.1⟩ qp l impulse a h g).trans ?_
  gcongr
  linarith

end
end CoulombR12.CutWindow
