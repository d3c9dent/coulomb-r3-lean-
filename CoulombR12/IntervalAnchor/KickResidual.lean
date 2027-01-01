import CoulombR3.Section3.KickResidual
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.RestoreSlow

/-! Generalization of the indicated arguments of CoulombR3.Section3.KickResidual to the whole interval.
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

abbrev spanOnInterval (B : CoulombR12.IntervalBackground) := Icc (-B.Tbar) B.T

theorem zeroOnInterval (B : CoulombR12.IntervalBackground) : 0 ∈ spanOnInterval B := ⟨neg_nonpos.mpr B.hTbar.le,B.hT.le⟩

variable {L : RoughSpatialField} {f : ℝ → R3}
    {t₁ r : ℝ} {i₀ : Fin n}

structure FieldOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) : Prop where
  pos : ∀ t ∈ Icc 0 B.T, L.value t = B.E t
  neg : ∀ t < 0, L.value t = 0
  bound : L.bound = B.L0

variable (Y₀ : RoughLeg (spanOnInterval B) L.value f)

lemma to_spanOnInterval (v : P.t₁ ≤ B.T) : Icc 0 P.t₁ ⊆ spanOnInterval B :=
  Icc_subset_Icc (zeroOnInterval B).1 v

def deltaOnInterval (P : GroupSystem n) (i : Fin n) (Y : RoughLeg (spanOnInterval B) L.value f) (t : ℝ) :=
  ‖P.x i t-Y.x t‖ + ‖P.v i t-Y.v t‖

def gapFOnInterval (P : GroupSystem n) (i : Fin n) (Y : RoughLeg (spanOnInterval B) L.value f) (t : ℝ) :=
  fieldAtOnInterval B P i t - L.value t (Y.x t)

end Kick
end
end CoulombR3.Section3.TreeVolume
