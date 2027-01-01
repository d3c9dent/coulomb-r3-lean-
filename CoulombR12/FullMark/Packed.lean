import CoulombR12.FullMark.Radius

/-! Projection of a block law with its atomic clock and one extra absolute phase. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags weak : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

def discard (x : PhasePoint × RoughPin) : Returns.Chart.Twin := (x.1,x.2.2)

theorem packed (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (v : ℝ)
    (L : Volume.Shell q₀) (U : Set (Sym2 (Fin n))) (j : Ed q₀)
    (pair : paired q₀ j) (E : Set (PhasePoint × RoughPin)) :
    (volume.prod (Volume.laws w cal A v L U j)) E ≤
      ENNReal.ofReal ((n:ℝ) * Volume.flat B A n (L.speed j)) * volume (discard '' E) := by
  let G := toMeasurable volume (discard '' E)
  have mg : MeasurableSet G := measurableSet_toMeasurable ..
  have m : Measurable discard := measurable_fst.prodMk measurable_snd.snd
  have sub : E ⊆ discard ⁻¹' G := fun y i =>
    subset_toMeasurable volume _ (mem_image_of_mem _ i)
  apply (measure_mono sub).trans
  rw [← measure_toMeasurable (μ:=volume) (discard '' E)]
  change _ ≤ _ * (volume.prod (volume : Measure PhasePoint)) G
  rw [Measure.prod_apply (mg.preimage m),Measure.prod_apply mg,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  exact le_trans (measure_mono (show Prod.mk x ⁻¹' (discard ⁻¹' G) ⊆ univ ×ˢ (Prod.mk x ⁻¹' G) from
      fun _ h => ⟨trivial,h⟩)) (Measured.packed w cal A v L U j pair (Prod.mk x ⁻¹' G))

end
end CoulombR12.FullMark
