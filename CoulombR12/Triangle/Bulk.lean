import CoulombR3.Section3.ResidenceBulk
import CoulombR12.FineGate.Slow
import CoulombR12.RepeatMeasure.Rate

/-! A short-lag exclusion for any two distinct fixed endpoints on a stopped prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Triangle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
open Comparison (monitor Check Represents Grouped region)
open LaunchTest (fine tolerance)
attribute [local irreducible] Density.move
variable {n k m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ}
    {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {P : GroupSystem n} {w : Coordinates.Range} {A : Graph.Settings}
    {Λ : Finset ℝ} {D₀ Z : ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {H : SimpleGraph (Fin n)} {i j : Fin n}
    {chk : Check F S c d D 0 n}
open ChordData (sharp floorV)
open TreeVolume (here spanR)
open VelocityPath (Smooth errorFee)
open ChordFlight (fee fee₀ Near)
variable {cal : Passages.Angles.Calibration F.base} {b l : ℕ} {χ : ℝ}
    {Q : GroupSystem n} {o : Fin n} {e : RoughPin} {y : PhasePoint}
    {V : ℝ → R3} {X : ℝ → PhasePoint}
open FineGate (Sizes Fit Pass gate clamp delay sweep narrow wide)
open Passages.Angles (Calibration)
open ChordData (Pin Close)
variable {Y : ℝ → PhasePoint} {μ : Measure R3} {U : Set RoughPin}
    (pn : Sizes F w Z α k b l n)

open TwoChords.Residence (shellC shellC_pos positive_time)

def width (w : Coordinates.Range) (cal : Calibration F.base) :=
  max (AnchorPath.width cal) (4*shellC F.base w.β)

def Strip (w : Coordinates.Range) (cal : Calibration F.base) (P : GroupSystem n) (i j : Fin n) :=
  ∃ C : ℝ, (n:ℝ)^(-(1/3:ℝ)) ≤ C ∧
    ∃ E : Set ℝ, MeasurableSet E ∧ volume E ≤ ENNReal.ofReal (width w cal * narrow n) ∧
      ∀ t ∈ Icc 0 P.t₁, P.r i j t ≤ C*narrow n → t ∈ E

lemma strip (h : ∃ C, AnchorPath.Pair cal P i j C) : Strip w cal P i j := by
  obtain ⟨C,b⟩ := h
  obtain ⟨E,m,v,e⟩ := b.thin (r:=narrow n)
  exact ⟨C,b.floor,E,m,v.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by unfold narrow; positivity))),e⟩

lemma bulk {w₀ : Targets} (tr : Stopped F w A D₀ Z Λ w₀ hn hc x)
    (a₁ : Comparison.Facts cal w A P) (ne : i ≠ j) : Strip w cal P i j := by
  let q := (n:ℝ)^(-(1/3:ℝ))
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have qp : 0 < q := Real.rpow_pos_of_pos np _
  have dp : 0 < narrow n := Real.rpow_pos_of_pos np _
  have c := (TwoChords.Residence.measured tr.orbit hn A.ap a₁.groups).1
  have b (t) (ht : t ∈ Icc 0 P.t₁) : q ≤ P.qScale i j t := by
    have g := (localPair_trace_of_bulk tr.orbit hn A.ap a₁.groups ne ht).1
    rwa [tr.setup.size] at g
  let E := {t ∈ Icc 0 P.t₁ | P.r i j t ≤ q*narrow n}
  have a : volume E ≤ ENNReal.ofReal (width w cal * narrow n) := by
    refine (positive_time c (shellC_pos ..) ne qp b _ (mul_pos qp dp)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    change 4*shellC F.base w.β*(q*narrow n)/q ≤ _
    rw [show 4*shellC F.base w.β*(q*narrow n)/q = 4*shellC F.base w.β*narrow n by field_simp]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) dp.le
  exact ⟨q,le_rfl,_,measurableSet_toMeasurable volume E,(measure_toMeasurable ..).trans_le a,
    fun _ h u => subset_toMeasurable volume E ⟨h,u⟩⟩

end
end CoulombR12.Triangle
