import CoulombR12.BlockCost.Scale

/-! Price of a projected pair at one date with the auxiliary interval divided out. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.BlockCost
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
open CoulombR3.Section2.Background
open BlockVolume (Index date targets sliceCost)
open FirstEquality (power power_plus power_le)
variable {θ : ℝ}

variable (band : Band N q h ξ) (pr : Price F C A N τ)
    (tp : 0 < τ) (l : 5*τ ≤ ξ) (ap : 0 < A) (rp : 0 ≤ ρ) (ru : ρ+τ ≤ 1/12)

include band pr tp l ap rp in
lemma slab :
    step N q h ≤ wide N ρ q/q ∧ step N q h ≤ A ∧
    DatedPin.factor F C 1 * wide N ρ q ≤ wide N (ρ+τ) q := by
  have np := zero_lt_one.trans_le pr.nn
  have p := Passages.Marks.radius_pos np band.qp
  have tall := band.tall pr tp l
  have q₀ := band.qp
  refine ⟨div_le_div_of_nonneg_right ?_ q₀.le,?_,?_⟩
  · exact (div_le_self p.le (show 1 ≤ Real.sqrt h by linarith [pr.big])).trans
      (le_mul_of_one_le_right p.le (Real.one_le_rpow pr.nn rp))
  · rw [step,scaleP,div_le_iff₀ q₀,div_le_iff₀ (Real.sqrt_pos.mpr band.hp)]
    have s := (div_le_iff₀ ap).mp (pr.room.trans tall)
    exact (band.length np).trans ((mul_le_mul_of_nonneg_right s q₀.le).trans_eq (by ring))
  rw [wide,wide,Real.rpow_add np]
  exact (mul_le_mul_of_nonneg_right pr.factor (by positivity)).trans_eq (by ring)

def expense (U : Set Pin) (N q h τ s : ℝ) :=
  sliceCost U s (step N q h) (scaleP N q h*N^τ) / ENNReal.ofReal (step N q h)

def launchSet (F : FlowData a T) (J : Set PhasePoint) (N q τ ρ C M A : ℝ) :=
  targets F J (wide N (ρ+τ) q) q C M A

include band pr tp l ap rp in
theorem charge (mp : 1 ≤ M) (cp : 1 ≤ C) (hs : s ∈ Icc 0 T)
    (g : ∀ x ∈ E, Clue F J s N q (scaleP N q h*N^τ) (wide N ρ q) C x.1 x.2) :
    volume E ≤ expense (launchSet F J N q τ ρ C M A) N q h τ s := by
  have np := zero_lt_one.trans_le pr.nn
  obtain ⟨a,b,c⟩ := slab band pr tp l ap rp
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (band.pos np)))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact BlockVolume.slice hs g cp band.qp (Passages.Marks.wide_pos np band.qp) mp c a b

end
end CoulombR12.BlockCost
