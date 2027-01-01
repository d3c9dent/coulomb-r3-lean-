import CoulombR12.CoreEstimate.Budget
import CoulombR12.CoreEstimate.Pair

/-! Kepler impulse and signed intercept on the available part of the true trajectory. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CoreEstimate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}

variable (d : Input cal f β C₇ s H G)

variable {Y : IsolatedPair} (l : ActualPair B e G Y)
    (m : Motion B cal f s β K) (hb : b ∈ Icc 0 P.t₁) (short : |b-s| ≤ H)

include d m hb short l in
theorem close :
    (∀ u ∈ uIcc s b, ‖(P.x e.left u-P.x e.right u)-K.z u‖ <
      P.r e.left e.right u/2) ∧
    (∫ u in min s b..max s b, ‖impulseError P e.left e.right K u‖ ≤
      2*(inner cal C₇*G)) := by
  have g := d.toCenter
  have low := le_min g.date.1 hb.1
  have high := max_le g.date.2 hb.2
  have top := high.trans d.actual.stop
  have small : max s b - min s b ≤ 1 := by linarith [top.trans B.hT_le_one]
  have near : s-min s b ≤ H ∧ max s b-s ≤ H := by
    rcases le_total s b with y|y
    · rw [min_eq_left y,max_eq_right y,sub_self]
      exact ⟨g.short.le,(le_abs_self _).trans short⟩
    rw [min_eq_right y,max_eq_left y,sub_self]
    exact ⟨(le_abs_self _).trans ((abs_sub_comm s b).trans_le short),g.short.le⟩
  have pred := f.hardpredict_core_of_pin Y K l.stop l.count (m.count.trans l.count.symm)
    (fun x _ => l.radius x) (min_le_left s b) (le_max_left s b) low
    (high.trans_eq l.stop.symm) (top.trans_eq m.total.symm) small g.short.le
    (g.small.trans (half_le_self f.law.lp.le)) near.1 near.2 d.gp.le l.ext g.central
    ((l.pos s).trans m.anchor.symm) ((l.vel s).trans m.speed.symm)
  dsimp only at pred
  rw [l.slope] at pred
  obtain ⟨a,_,r⟩ := pred d.bootstrap
  refine ⟨fun u h => ?_,?_⟩
  · have k := a u h
    rwa [l.radius,l.pos] at k
  simp only [impulseError]
  simp_rw [l.pos,l.count] at r
  exact r.trans d.paid

include d m hb short in
lemma predict (est : ∀ u ∈ uIcc s b, ‖(P.x e.left u-P.x e.right u)-K.z u‖ <
      P.r e.left e.right u/2) :
    ‖K.z b - (b-s) • K.v b‖ ≤ heightCost cal C₇ * Real.log P.N * f.p := by
  have g := d.toCenter
  have sub : Icc 0 P.t₁ ⊆ Icc 0 K.T :=
    Icc_subset_Icc_right (d.actual.stop.trans_eq m.total.symm)
  have radial (u) (hu : u ∈ uIcc s b) :
      slope cal.c C₇/2*(f.p+f.Q*|u-s|) ≤ ‖K.z u‖ := by
    have h := JumpArc.center s hu
    rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)] at h
    have a := (f.radial_profile_at_pin g.date g.central u
      (uIcc_subset_Icc g.date hb hu)
      ((h.trans short).trans (g.small.trans (half_le_self f.law.lp.le)))).1
    rw [d.lower] at a
    have y : P.r e.left e.right u ≤ ‖(P.x e.left u-P.x e.right u)-K.z u‖+‖K.z u‖ :=
      norm_le_norm_sub_add ..
    unfold JumpArc.slope
    rw [div_mul_eq_mul_div]
    linarith only [a,y,est u hu]
  have h := Intercept.bound (sub g.date) (sub hb) f.hQ f.hQ1 f.p_pos (half_pos d.cp)
    cal.tp (by rw [m.count];exact d.size) (m.total.trans_le B.hT_le_one)
    (by rw [m.count];exact d.deflect) (C:=C₇) (by rw [m.anchor];exact g.central) radial
  rw [m.count] at h
  exact h

end
end CoulombR12.CoreEstimate
