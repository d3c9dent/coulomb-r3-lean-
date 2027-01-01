import CoulombR12.Returns.Selected
import CoulombR12.ElasticVolume.Phase

/-! A restricted elastic seed costs a third power of the hit tolerance, on the full space of outgoing variables. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Background
open TreeVolume (pre)
open KeplerVolume (Sample before before_vol left right shift drift return_vol shift_vol group group_vol
  unshear state tendsto_run transfer clock)
open Returns (Seed Threshold Weights)
open DatedPin (Pin)
variable {a T s t N p r d R q τ h α M : ℝ} {n : ℕ}
    {F : FlowData a T} {D : ℝ → ℝ} {Y : Set Sample} {U : Set Seed} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
attribute [local irreducible] Density.move KeplerVolume.run

open Returns (selected seeds)

def range (T R : ℝ) : Set Seed :=
  (Icc 0 T ×ˢ ball 0 R) ×ˢ (ball 0 R ×ˢ ball 0 R)

theorem restrict (T R : ℝ) : seeds T R = volume.restrict (range T R) := by
  rw [seeds,Returns.launches,Returns.pairs,Returns.times,Returns.velocities,
    Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  rfl

def allowed (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (R d p : ℝ) (n : ℕ) :=
  selected F.toDensity S R d p n ∩ range T R

lemma allowed_vol (h : Returns.Admissible W F.toDensity) (S : Threshold W (Initial.law F.extended))
    (hr : 0 < R) (hd : 0 < d) (hp : 0 < α) :
    ∀ᶠ n : ℕ in atTop, volume (allowed F S R d ((n:ℝ)^(-α)) n) ≤
      ENNReal.ofReal ((n:ℝ)^(-α/3)) := by
  filter_upwards [h.volume S F.base.hT.le hr hd hp,eventually_gt_atTop (0:ℕ)]
    with n u np
  have p : 0 < (n:ℝ) := by exact_mod_cast np
  have e := u ((n:ℝ)^(-α)) (by positivity) le_rfl
  have v := ENNReal.ofReal_le_ofReal e
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),restrict,
    range,
    Measure.restrict_apply' ((measurableSet_Icc.prod measurableSet_ball).prod
      (measurableSet_ball.prod measurableSet_ball)),←Real.rpow_mul p.le,
    show -α * (1/3) = -α/3 by ring] at v
  exact v

end
end CoulombR12.ElasticVolume
