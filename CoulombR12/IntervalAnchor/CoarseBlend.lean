import CoulombR3.Section3.CoarseBlend
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.KickResidual

/-! Generalization of the indicated arguments of CoulombR3.Section3.CoarseBlend to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 80000
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ}
open SimpleGraph Sync PinMoment Repeat Pins.Powers
variable {P Q : GroupSystem n} {T : Twin P Q} {H : Full n} {B : CoulombR12.IntervalBackground}
  {U : Pins.Calibration} {A M d Z D Y C v : ℝ} {k i j b : ℕ} {t : Pins.Times n}
  {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
  {w : Coordinates.Range} {ε : ℝ}
attribute [local irreducible] wide levels fine size
open Replay Reduction.Blocks Coordinates.Range Restoration
variable {q q' : Branch H} {m m' : Mode H} {b₀ η : ℝ}
    {t₀ : H.verts → ℝ} {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)}
    {x y z : H.verts}
open Kick
variable {o : Orientation q} {v : Times q} {use : Set (Ed q)} {cp : 1 ≤ C}
variable {σ : Finset (Ed q)} {tree : q.tree.IsTree} {away : Away o x}
    {p : H.verts → RoughPin} {L : RoughSpatialField} {z₃ : PhasePoint}
variable {a₁ b₁ y₁ y₂ : H.verts}
open Section2.Reduction
variable {J₁ : Board q x} {ask short : H.verts → H.verts → Prop}
  {data : RoughFieldData B.Tbar B.T}
variable {μ : H.verts → Measure RoughPin} {ν : Ed q → Measure RoughPin}
    {M₀ r₀ : ℕ} {free : H.verts → Prop}

def rootTimeOnInterval (B : CoulombR12.IntervalBackground) (s : ℝ) : Kick.spanOnInterval B :=
  projIcc _ _ ((Kick.zeroOnInterval B).1.trans (Kick.zeroOnInterval B).2) s

end
end CoulombR3.Section3.TreeVolume
