import CoulombR12.BlockVolume.Lift

/-! Displace an encounter date within its half-open slab, including the negative initial slab. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3
open KeplerVolume (Sample left left_vol right shift shift_vol run iterate_vol state tendsto_run
  group group_vol return_vol transfer)
open DatedPin (Pin)
open JumpReading (source Clue Seen)
open Passages (radius)
open Passages.Marks (wide)
open PinDensity (scaleP)
open MarkPins (signal child)
variable {n i : ℕ} {a T N p q r A h C s t u v M H D R τ ρ ξ δ : ℝ}
    {F : FlowData a T} {x y z : PhasePoint} {W : R3} {J : Set PhasePoint}
    {U : Set Pin} {E : Set (PhasePoint × PhasePoint)} {I : Set ℝ}
attribute [local irreducible] Density.move KeplerVolume.run

lemma larger (l : signal F J p x y) (u : p ≤ R) : signal F J R x y := by
  obtain ⟨i,j,⟨a,b,s,c,t,d,e,f,g⟩,h,k⟩ := l
  exact ⟨i,j,⟨a,b,s,c,t,d,e,f.trans u,g.trans u⟩,h.trans u,k.trans u⟩

lemma advance (l : Seen F J p s z W) (hs : s ∈ Icc 0 T)
    (speed : ‖W‖ ≤ C*q) (cp : 1 ≤ C) (qp : 0 < q) (pp : 0 < p) (mp : 1 ≤ M)
    (le : DatedPin.factor F C 1*p ≤ R) (length : t ∈ Ioc (s-u) s)
    (small : u ≤ p/q) (off : u ≤ A) :
    JumpPin.Launch F J R q C M A (z,t,W) := by
  have pr := (le_mul_of_one_le_left pp.le
    (DatedPin.factor_lo F (zero_lt_one.trans_le cp) (show (0:ℝ) ≤ 1 by norm_num))).trans le
  have ht : max t 0 ∈ Icc 0 T := ⟨le_max_right ..,max_le (length.2.trans hs.2) (Initial.ends F)⟩
  have r : u ≤ M*R/q :=
    small.trans (div_le_div_of_nonneg_right
      (pr.trans (le_mul_of_one_le_left (pp.le.trans pr) mp)) qp.le)
  obtain ⟨w,e,h⟩ := l.parent
  refine ⟨⟨w,e,h.trans pr⟩,⟨?_,length.2.trans hs.2⟩,?_,speed,fun _ => ?_⟩
  · change -A ≤ t
    linarith only [off,length.1,hs.1]
  · change -(M*R/q) ≤ t
    linarith only [r,length.1,hs.1]
  refine larger (DatedPin.move_signal l hs ht (zero_lt_one.trans_le cp)
    (by norm_num : (0:ℝ) ≤ 1) qp pp ?_ ?_) le
  · simpa [Prod.norm_def] using speed
  rw [one_mul,abs_of_nonpos (sub_nonpos.mpr (max_le length.2 hs.1))]
  linarith only [small,length.1,le_max_left t (0:ℝ)]

end
end CoulombR12.BlockVolume
