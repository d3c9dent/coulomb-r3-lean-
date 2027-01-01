import CoulombR12.Insertion.Boundary
import CoulombR12.Insertion.Labels

/-! Every marked edge meeting an admitted graph is already present. -/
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

variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {f : Sym2 (Fin n) → LocalEdge P} {D₁ Z₁ : ℝ} {b₁ : ℕ}
open CoulombR12.Passages.Graph (sums flags stamps)

theorem complete (b : EdgeBounds w B A ε H hn hc) (s : Dates.Ready cal A w.p Λ d₀ M P)
    (ep : 2*ε ≤ w.p.nu) (tiny : w.p.nu < A.ψ/10^8) :
    Complete H (flags B A.ψ (labels hn hc)) := by
  intro e he inc
  by_contra miss
  obtain ⟨nd,tag⟩ := (Finset.mem_filter.mp he).2
  have z := b.touching e (Coordinates.touch nd miss inc)
  rw [← s.size] at z
  have a := Real.rpow_lt_rpow_of_exponent_lt (by linarith [s.setup.n₃] : 1 < P.N)
    (by linarith [A.pp,Pruning.factor_lower B A] : 2*ε < Graph.inflation B A.ψ)
  exact a.not_ge ((Pruning.peak_lower s.setup tag).trans z)

end
end CoulombR12.Insertion
