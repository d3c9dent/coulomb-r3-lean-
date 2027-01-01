import CoulombR12.Ordering.Marked
import CoulombR3.Section3.CoordinatesInner

/-! Reference response with the true number of time cells. Only the bottom of the numerical list changes. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

def stages (B : VlasovBackground) (w : Coordinates.Range) :=
  (Pruning.cells B+1)*(w.g+1) - 1

lemma stages_eq (B : VlasovBackground) (w : Coordinates.Range) :
    (stages B w : ℝ)+1 = ((Pruning.cells B:ℝ)+1)*((w.g:ℝ)+1) := by
  have t : 1 ≤ (Pruning.cells B+1)*(w.g+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [stages,Nat.cast_sub t]
  push_cast
  ring

def initialPower (B : VlasovBackground) (w : Coordinates.Range) (ε : ℝ) (r : ℕ) :=
  100*((Pruning.cells B:ℝ)+1)*((w.g:ℝ)+1)*(ε+Scales.levels w (r+1))

def powers (p : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) : CoordPowers w.J :=
  { Scales.list p r idx with
    G := stages B w
    hlast := by
      intro active
      have u := Scales.coordpowers p idx scale (Nat.sub_lt active Nat.one_pos)
      change 100*((stages B w:ℝ)+1)*(ε+Scales.levels w (r+1)) < Scales.lo w r (w.J-1)/1000
      rw [stages_eq]
      linarith only [u,(Scales.bounds w r (w.J-1)).1] }

theorem reference (p : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1)
    (nn : 1 ≤ N) (j : ℕ) :
    N^(initialPower B w ε r) ≤ cap (powers p idx scale) j N := by
  apply Real.rpow_le_rpow_of_exponent_le nn
  refine le_trans (le_of_eq ?_) (floor_level (powers p idx scale) j)
  change initialPower B w ε r = 100*((stages B w:ℝ)+1)*(ε+Scales.levels w (r+1))
  rw [stages_eq,initialPower]
  ring

theorem levels (p : Scales.Tiny w ε) (idx : r ≤ w.g)
    (scale : ((Pruning.cells B:ℝ)+1)*w.p.nu ≤ 1) (A : Graph.Settings)
    (dp : 0 < δ) (gp : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, Bands (powers p idx scale) (Scales.params w r) A.A w.σ g n δ :=
  tendsto_natCast_atTop_atTop.eventually (bands _ w.active rfl
    ((Scales.limit w r).trans (min_le_right ..)) A.ap.le dp gp)

end
end CoulombR12.Insertion
