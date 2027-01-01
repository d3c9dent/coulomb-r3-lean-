import CoulombR12.Fan.Track

/-! The ordinary edge estimate includes a strict hit at either endpoint of the time interval. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

def unitCost (B : IntervalBackground) (R : ℝ) :=
  let C := 2 * ((10+2*R)+3+B.Emax)
  3 * (2+R) * (B.Cf * ((4 * Real.pi / 3)^2) * C^6) +
  3 * (B.Cf * unitBallVolumeR3^2 * C^6)

theorem unitCost_nn (B : IntervalBackground) (hR : 0 ≤ R) : 0 ≤ unitCost B R := by
  have := B.hCf
  unfold unitCost
  positivity

def supported (B : IntervalBackground) (z : PhasePoint) := ‖z.1‖ + ‖z.2‖ ≤ B.C0

open scoped Initial

theorem estimate (hs : s ≤ B.T) (hR : B.C0 + B.Emax ≤ R)
    (h : Track s b R X) (hb : 0 < b) (hu : 0 < u) (hu1 : u ≤ 1) (hbu : Real.sqrt b ≤ u)
    (i : ∀ z ∈ U, supported B z ∧ ∃ t ∈ Icc 0 s, speed b (X t) (free B z t) ≤ u ∧
      fanHitScore b (X t) (free B z t) < 5*b) :
    (Initial.law B).real U ≤ unitCost B R * b^2 * (Real.sqrt b + u^2) := by
  have rn : 0 ≤ R := by linarith [B.hC0,B.hEmax]
  have hb1 := (Real.sqrt_le_iff.mp (hbu.trans hu1)).2
  obtain ⟨E,G,f,g,j⟩ := aggregate B (trial B 1) 0 (fun t => (X t).1) (fun t => (X t).2)
    hs hb (by simpa using hb1) (by linarith : 10 ≤ 10+2*R) (by norm_num : (0:ℝ) ≤ 3)
    (by positivity : 0 ≤ 2+R) h.meas.fst h.meas.snd h.cont.snd h.integral hu hbu hu1 h.cut
  have cover : U ⊆ E ∪ G := by
    intro z hz
    obtain ⟨a,t,m,k,l⟩ := i z hz
    refine j z ⟨t,m,?_,k,l⟩
    have w := fan_characteristic_speed_bound B.toVlasovBackground z a (Icc_subset_Icc le_rfl hs m)
    exact (norm_sub_le _ _).trans (by linarith [h.speed t m])
  refine ((measureReal_mono (μ:=Initial.law B) cover).trans (measureReal_union_le E G)).trans ?_
  refine (add_le_add f g).trans ?_
  unfold unitCost
  have := B.hCf
  dsimp only
  rw [mul_add _ (Real.sqrt b) (u^2),add_mul]
  apply add_le_add
  · rw [add_mul]
    exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)


end
end CoulombR12.Fan
