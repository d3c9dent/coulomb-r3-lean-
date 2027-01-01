import CoulombR3.Section3.KickTransfer
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.KickResidual
import CoulombR12.IntervalAnchor.RestoreSlow

/-! Generalization of the indicated arguments of CoulombR3.Section3.KickTransfer to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff
namespace CoulombR3.Section3.TreeVolume
open Section1 Section2 Section2.Particles Diagonal Orbit Coordinates
noncomputable section
set_option maxHeartbeats 1400000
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
namespace Kick
variable {e : LocalEdge P} {F : PulseProfile P e.left e.right} {s a N : ℝ} {l : LocalTestParams}
variable {L : RoughSpatialField} {f : ℝ → R3}
    {t₁ r : ℝ} {i₀ : Fin n}
variable (Y₀ : RoughLeg (spanOnInterval B) L.value f)

lemma delta_nnOnInterval (P : GroupSystem n) (i : Fin n) (s : ℝ) :
    0 ≤ deltaOnInterval P i Y₀ s := by unfold deltaOnInterval; positivity

end Kick
end
end CoulombR3.Section3.TreeVolume
