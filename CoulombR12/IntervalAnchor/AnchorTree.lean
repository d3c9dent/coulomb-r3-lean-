import CoulombR3.Section3.AnchorTree
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.CoarseBlend
import CoulombR12.IntervalAnchor.KickResidual
import CoulombR12.IntervalAnchor.LagMotion
import CoulombR12.IntervalAnchor.SpeedFlow

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorTree to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 420000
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
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}
variable {i₀ j₀ : Fin n} {e : LocalEdge P} {G₁ : PulseProfile P e.left e.right}
    {Y₀ Q O D' H₁ τ δ₁ : ℝ} {z₀ : R3}
variable {y₁ y₂ v₁ v₂ : V} {j₁ j₂ : I} {p : I → RoughPin} {Z₃ : V → PhasePoint}
namespace Frame
variable (h : Frame D I)

def viewOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (i : V) (t : ℝ) (z : PhasePoint) :=
  if i = h.left then (X t).1 else if i = h.right then (X t).2 else Lag.moveOnInterval B L t z

def plantOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) : PhasePoint :=
  if _g : h.free i then
    let j := h.idx i
    let k := h.pred i
    VelocityTest.startOnInterval B L (p j).1
      (h.viewOnInterval B L X k (p j).1 (plantOnInterval B L X p k) + h.direct j (p j).2)
  else 0
termination_by D.dist h.left i
decreasing_by
  have d := far_pos h.layout.tree _g.1
  rw [pred, first_stem d]
  exact Nat.lt_of_succ_le (treeParent_spec ..).2.le

def walkOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (i : V) (t : ℝ) := h.viewOnInterval B L X i t (h.plantOnInterval B L X p i)

lemma walk_leftOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walkOnInterval B L X p h.left t = (X t).1 := by simp [walkOnInterval,viewOnInterval]

lemma walk_rightOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) : h.walkOnInterval B L X p h.right t = (X t).2 := by simp [walkOnInterval,viewOnInterval,h.ne.symm]

lemma walk_freeOnInterval (g : h.free y₁) (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) (t : ℝ) :
    h.walkOnInterval B L X p y₁ t = Lag.moveOnInterval B L t (h.plantOnInterval B L X p y₁) := by
  rw [walkOnInterval,viewOnInterval,ite_eq_right g.1,ite_eq_right g.2]

lemma move_startOnInterval (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (t : ℝ) (z : PhasePoint) :
    Lag.moveOnInterval B L t (VelocityTest.startOnInterval B L t z) = z := by
  have i := (rootTimeOnInterval B t).property
  exact (L.flow_restart i (Kick.zeroOnInterval B) i (g:=fun _ => 0) integrableOn_zero z).trans
    ((L.flow i _).initial i _)

lemma stepOnInterval (g : h.free y₁) (B : CoulombR12.IntervalBackground) (L : RoughSpatialField) (X : ℝ → Pair)
    (p : I → RoughPin) :
    let j := h.idx y₁
    h.walkOnInterval B L X p y₁ (p j).1 = h.walkOnInterval B L X p (h.pred y₁) (p j).1 + h.direct j (p j).2 := by
  intro j
  rw [h.walk_freeOnInterval g,plantOnInterval,dite_eq_left g]
  exact move_startOnInterval .. 

end Frame
end
end CoulombR3.Section3.Anchor
