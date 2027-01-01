import CoulombR12.CutWindow.Near

/-! Negative measurement dates use the original free shear. -/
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

variable {a₀ a₁ : R3} (sr : 8*r ≤ q)
    (first : Near P U V x y r q (s,ve,a₀)) (last : Near P U V x y r q (t,ve,a₁))

include first last qp sr in
lemma prior (ns : s ≤ 0) (nt : t ≤ 0) : |t-s| ≤ 8*r/q := by
  have a := close first
  have b := close last
  simp only [pin,max_eq_right ns,max_eq_right nt,min_eq_left ns,min_eq_left nt] at a b
  let v := (gap P U V x y 0).2
  let w := (gap P U V x y 0).1
  have h (s : ℝ) (u : R3) (l : -1 ≤ s) (n : s ≤ 0)
      (e : ‖(ve-s • u)-w‖ ≤ r) (d : ‖u-v‖ ≤ r) :
      ‖(ve-w)-s • v‖ ≤ r+r := by
    have c : |s| ≤ 1 := abs_le.mpr ⟨l,n.trans zero_le_one⟩
    have g : ‖s • (u-v)‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) c).trans d
    convert (norm_add_le ..).trans (add_le_add e g) using 2
    module
  have u := h s a₀ first.1.1 ns a.1 a.2
  have y₁ := h t a₁ last.1.1 nt b.1 b.2
  have f := (norm_sub_le ..).trans (add_le_add u y₁)
  rw [show (ve-w-s • v)-(ve-w-t • v) = (t-s) • v by module,
    norm_smul,Real.norm_eq_abs] at f
  have d : q ≤ r+‖v‖ := first.2.1.trans ((norm_le_norm_sub_add _ _).trans (add_le_add a.2 le_rfl))
  rw [le_div_iff₀ qp]
  linarith only [f,mul_le_mul_of_nonneg_left
    (show q/2 ≤ ‖v‖ by linarith only [d,sr,qp]) (abs_nonneg (t-s))]

end
end CoulombR12.CutWindow
