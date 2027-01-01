import CoulombR12.RelativeDate.Ready

/-! Two pin scales, with the drift retained when undoing the negative time shear. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.RelativeDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Returns (Force Weights Threshold growth growth_pos growth_one Buffered)
open Returns.Chart (Twin gap gap_move record record_of_hit record_meas record_finite one_extra_dates)
attribute [local irreducible] Density.move Force.go
variable {a T D R r s t u q p Q M C d B τ c : ℝ}
    {n : ℕ} {P : Density T} {H G : Force T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {z : Twin} {F : FlowData a T}
open DatedForce (Visit Speed Screen delay delay_pos speed divide folded data)
variable {U L : ℝ}

open DatedForce (launch phases arrange)
open KeplerVolume (Sample clock)
open TreeVolume (pre)
variable {x : Sample} {o : Bool} {N : ℝ}

def width (N : ℝ) (y : RoughPin) :=
  max (N^2)⁻¹ (max ‖(pre y).2.1‖ (|min y.1 0| * ‖y.2.2‖))

def scale (N : ℝ) (y : RoughPin) := max (width N y) ‖y.2.2‖

lemma wp (np : 0 < N) (y : RoughPin) : 0 < width N y :=
  lt_of_lt_of_le (by positivity : 0 < (N^2)⁻¹) (le_max_left ..)

lemma sq (np : 0 < N) (y : RoughPin) : 0 < scale N y :=
  (wp np _).trans_le (le_max_left ..)

lemma drift (l : -1 ≤ x.2.1) :
    |min x.2.1 0| * scale N x.2 ≤ width N x.2 := by
  have a : |min x.2.1 0| ≤ 1 := abs_le.mpr ⟨le_min l (by norm_num),
    (min_le_right ..).trans zero_le_one⟩
  rw [scale,mul_max_of_nonneg _ _ (abs_nonneg _)]
  exact max_le (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)
    |>.trans (le_max_left ..)) a) ((le_max_right ..).trans (le_max_right ..))

lemma init (P : Density T) (H : Force T) (o : Bool) (tn : 0 ≤ T) (h : x.2.1 ≤ T) :
    let y := data P H o x
    let t := max x.2.1 0
    H.go P 0 t y.1 = (phases o x).1 ∧ P.move 0 t y.2 = (phases o x).2 := by
  have a : max x.2.1 0 ∈ Icc 0 T := ⟨le_max_right ..,max_le h tn⟩
  have b : clock T x.2.1 = max x.2.1 0 := min_eq_right a.2
  simp only [data,launch,b,H.go_comp P a (left_mem_Icc.mpr tn) a,H.go_self P a,
    P.move_comp a (left_mem_Icc.mpr tn) a,P.move_self a,and_self]

lemma spatial (o : Bool) (x : Sample) :
    dist (phases o x).1.1 (phases o x).2.1 = ‖(pre x.2).2.1‖ := by
  cases o <;> simp [phases,arrange,dist_eq_norm]

lemma phase (o : Bool) (x : Sample) :
    dist (phases o x).1 (phases o x).2 ≤ scale N x.2 := by
  have h : dist (phases o x).1 (phases o x).2 = ‖(pre x.2).2‖ := by
    cases o <;> simp [phases,arrange,dist_eq_norm]
  rw [h,Prod.norm_def]
  exact max_le (((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..))
    (le_max_right ..)

end
end CoulombR12.RelativeDate
