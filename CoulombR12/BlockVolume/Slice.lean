import CoulombR12.BlockVolume.Volume
import CoulombR12.BlockVolume.Move

/-! Joint volume with a time restriction. Each sign of the core contributes once. -/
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

def targets (F : FlowData a T) (J : Set PhasePoint) (R q C M A : ℝ) :=
  toMeasurable volume {w | JumpPin.Launch F J R q C M A w}

def strip (s u : ℝ) := {w : Pin | w.2.1 ∈ Ioc (s-u) s}

def sliceCost (U : Set Pin) (s u p : ℝ) :=
  2 * volume (closedBall (0:R3) p) * volume (U ∩ strip s u)

lemma slice (hs : s ∈ Icc 0 T)
    (g : ∀ x ∈ E, Clue F J s N q p r C x.1 x.2)
    (cp : 1 ≤ C) (qp : 0 < q) (pp : 0 < r) (mp : 1 ≤ M)
    (le : DatedPin.factor F C 1*r ≤ R)
    (small : u ≤ r/q) (off : u ≤ A) :
    ENNReal.ofReal u * volume E ≤ sliceCost (targets F J R q C M A) s u p := by
  let Z := targets F J R q C M A ∩ strip s u
  let B (b : Bool) := {x | Admits F s N (PinDensity.duration T (radius N q/q) b s) p Z x}
  have sub : Ioc (s-u) s ×ˢ E ⊆ B false ∪ B true := by
    rintro ⟨t,y⟩ ⟨l,i⟩
    obtain ⟨b,K,e,start,last,hz,m,v,h⟩ := g y i
    have j : (t,y) ∈ B b :=
      ⟨K,e,start,last,hz,m,subset_toMeasurable _ _ (advance h hs v cp qp pp mp le l small off),l⟩
    cases b
    · exact Or.inl j
    exact Or.inr j
  have k (b : Bool) : volume (B b) ≤ volume (closedBall (0:R3) p) * volume Z :=
    phase_volume (F:=F) (s:=s) (N:=N) (D:=PinDensity.duration T (radius N q/q) b s)
      hs (fun _ i => i)
  have l := (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add (k false) (k true)))
  rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,sub_sub_cancel,←two_mul,←mul_assoc] at l
  exact l

end
end CoulombR12.BlockVolume
