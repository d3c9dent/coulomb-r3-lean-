import CoulombR3.Section3.AnchorTrajectory
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorForce

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorTrajectory to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : CoulombR12.IntervalBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}
variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}
attribute [local instance high] smulPair smulPhase
variable {x y : Pair} {X : ℝ → Pair}
namespace Cut
variable (F : Cut N ρ)

def wideOnInterval (B : CoulombR12.IntervalBackground) := Icc (-1:ℝ) (B.T+1)

lemma padOnInterval (h : t ∈ Icc 0 B.T) : wideOnInterval B ∈ 𝓝 t := Icc_mem_nhds (by linarith [h.1]) (by linarith [h.2])

lemma insideOnInterval (h : t ∈ Icc 0 B.T) : t ∈ wideOnInterval B := mem_of_mem_nhds (padOnInterval h)

lemma alongOnInterval (B : CoulombR12.IntervalBackground) (h : ContinuousOn X (wideOnInterval B)) :
    ContinuousOn (fun t => dynOnInterval B F.force t (X t)) (wideOnInterval B) :=
  (F.contOnInterval B).comp_continuousOn (continuousOn_id.prodMk h)

lemma integralOnInterval (B : CoulombR12.IntervalBackground) (X : ℝ → Pair) (h : ContinuousOn X (wideOnInterval B)) :
    IntegrableOn (fun t => dynOnInterval B F.force t (X t)) (wideOnInterval B) := (F.alongOnInterval B h).integrableOn_Icc

def flowOnInterval (B : CoulombR12.IntervalBackground) (s : ℝ) :
    RoughIntegralFlow (-1) (B.T+1) (clockOnInterval B s) (dynOnInterval B F.force) :=
  RoughIntegralFlow.construct (insideOnInterval (clock_memOnInterval B s)) (F.nonnegOnInterval B) _ (F.integralOnInterval B)
    (fun t _ => F.boundOnInterval B t)

def solveOnInterval (B : CoulombR12.IntervalBackground) (s : ℝ) (x : Pair) := (F.flowOnInterval B s).atPhase x

lemma initialOnInterval (B : CoulombR12.IntervalBackground) (s : ℝ) (x : Pair) :
    F.solveOnInterval B s x (clockOnInterval B s) = x := (F.flowOnInterval B s).initial (insideOnInterval (clock_memOnInterval B s)) x

lemma pathOnInterval (B : CoulombR12.IntervalBackground) (s : ℝ) (x : Pair) : ContinuousOn (F.solveOnInterval B s x) (wideOnInterval B) :=
  (F.flowOnInterval B s).continuousOn x

lemma derivOnInterval (s : ℝ) (x : Pair) (h : t ∈ Icc 0 B.T) :
    HasDerivAt (F.solveOnInterval B s x) (dynOnInterval B F.force t (F.solveOnInterval B s x t)) t := by
  have i := insideOnInterval (clock_memOnInterval B s)
  have c := F.alongOnInterval B (F.pathOnInterval B s x)
  have j : t ∈ Ioo (-1:ℝ) (B.T+1) := ⟨by linarith [h.1],by linarith [h.2]⟩
  have d := intervalIntegral.integral_hasDerivAt_right
    ((c.mono (uIcc_subset_Icc i (insideOnInterval h))).intervalIntegrable)
    ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t j)
    (c.continuousAt (padOnInterval h))
  apply (d.const_add x).congr_of_eventuallyEq
  filter_upwards [padOnInterval h] with y hy
  exact (F.flowOnInterval B s).equation x y hy

end Cut
end
end CoulombR3.Section3.Anchor
