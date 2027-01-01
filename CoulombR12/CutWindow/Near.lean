import CoulombR12.CutWindow.Local

/-! At fixed spatial translation, the dates of a fast reading span O(r/q) locally. -/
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

def Close (P : Density T) (U V : Force T) (x y : PhasePoint) (r : ℝ) (u : RoughPin) :=
  -1 ≤ u.1 ∧ u.1 ≤ T ∧ dist (pre u).2 (gap P U V x y (pin u.1)) ≤ r

def Near (P : Density T) (U V : Force T) (x y : PhasePoint) (r q : ℝ) (u : RoughPin) :=
  Close P U V x y r u ∧ q ≤ ‖u.2.2‖ ∧ ‖(pre u).2.1‖ ≤ ‖u.2.2‖

variable {a₀ a₁ : R3} (sr : 8*r ≤ q)
    (first : Near P U V x y r q (s,ve,a₀)) (last : Near P U V x y r q (t,ve,a₁))

include first in
lemma close :
    ‖(ve - (min s 0) • a₀) - (gap P U V x y (pin s)).1‖ ≤ r ∧
    ‖a₀ - (gap P U V x y (pin s)).2‖ ≤ r := by
  have a := first.1.2.2
  rw [dist_eq_norm,Prod.norm_def] at a
  exact max_le_iff.mp a

include first last st tt qp sr impulse short in
lemma forward : |t-s| ≤ 4*r/q := by
  have a := close first
  have c := close last
  simp only [pin,max_eq_left st.1,max_eq_left tt.1,min_eq_right st.1,min_eq_right tt.1,
    zero_smul,sub_zero] at a c
  let b := ‖a₀‖
  let f := gap P U V x y
  have l : q ≤ b := first.2.1
  have g : ‖ve‖ ≤ b := by
    simpa only [pre,min_eq_right st.1,zero_smul,sub_zero] using first.2.2
  have h : ‖f s‖ ≤ 2*b := by
    rw [Prod.norm_def]
    have d : ‖(f s).1‖ ≤ ‖ve‖+r := norm_le_norm_add_const_of_dist_le
      (by rw [dist_comm,dist_eq_norm];exact a.1)
    have e : ‖(f s).2‖ ≤ b+r := norm_le_norm_add_const_of_dist_le
      (by rw [dist_comm,dist_eq_norm];exact a.2)
    exact max_le (by linarith only [d,g,l,sr,qp]) (by linarith only [e,l,sr,qp])
  have x₀ : ‖(f t).1-(f s).1‖ ≤ r+r := by
    rw [←dist_eq_norm]
    exact (dist_triangle_left _ _ ve).trans (by simpa only [dist_eq_norm] using add_le_add c.1 a.1)
  have d := linear st tt short impulse h l
  have e : ‖(t-s) • (f s).2‖ ≤ r+r+b/4*|t-s| :=
    le_trans (norm_le_norm_add_const_of_dist_le
      (by rw [dist_comm,dist_eq_norm];exact d)) (add_le_add x₀ le_rfl)
  rw [norm_smul,Real.norm_eq_abs] at e
  have y₀ : b ≤ r+‖(f s).2‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add a.2 le_rfl)
  rw [le_div_iff₀ qp]
  linarith only [e,mul_le_mul_of_nonneg_left
    (show q/2 + b/4 ≤ ‖(f s).2‖ by linarith only [l,y₀,sr,qp]) (abs_nonneg (t-s))]

end
end CoulombR12.CutWindow
