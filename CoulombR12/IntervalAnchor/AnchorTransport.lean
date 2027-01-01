import CoulombR3.Section3.AnchorTransport
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.SpeedEdge
import CoulombR12.IntervalAnchor.SpeedImpulse

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorTransport to the whole interval.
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
variable {φ : V → Fin n} {m₁ : Bool} {D₁ : ℝ}

def PinsCloseOnInterval (B : CoulombR12.IntervalBackground) (P : GroupSystem n) (φ : V → Fin n)
    (p : I → RoughPin) (d : ℝ) :=
  ∀ i, i ≠ h.slot → (p i).1 ∈ Icc (-B.Tbar) P.t₁ ∧
    ‖(p i).2 - (actual P (φ (h.old i)) (p i).1 -
      actual P (φ (h.before (h.old i))) (p i).1)‖ ≤ d

lemma directsOnInterval (g : h.free y₁) (m : h.PinsCloseOnInterval B P φ p D₁) :
    let j := h.idx y₁
    (p j).1 ∈ Icc (-B.Tbar) P.t₁ ∧
      ‖h.direct j (p j).2 - (actual P (φ y₁) (p j).1 -
        actual P (φ (h.pred y₁)) (p j).1)‖ ≤ D₁ := by
  intro j
  have d : h.out j = y₁ := h.out_idx g.1
  have u := m j ((h.free_iff j).mp (d.symm ▸ g))
  have e := h.orient j (fun y => actual P (φ y) (p j).1)
  rw [d] at e
  refine ⟨u.1,?_⟩
  rw [←e]
  unfold direct;split
  · exact u.2
  rw [neg_sub_neg,norm_sub_rev]
  exact u.2

structure TracksOnInterval (B : CoulombR12.IntervalBackground) (P : GroupSystem n) (φ : V → Fin n) (X : ℝ → Pair)
    (W H₁ : ℝ) : Prop where
  first : ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖(X t).1-actual P (φ h.left) t‖ ≤ H₁
  second : ∀ t ∈ Icc (-B.Tbar) P.t₁, ‖(X t).2-actual P (φ h.right) t‖ ≤ H₁
  others : ∀ i, h.free i → BoundOnInterval B P (φ i) W

def cascadeOnInterval (B : CoulombR12.IntervalBackground) (k : ℕ) (x d W : ℝ) := (16*ampOnInterval B)^k * (x+d+W)

lemma cascade_geOnInterval (B : CoulombR12.IntervalBackground) (k : ℕ) (x₀ : 0 ≤ H₁) (d : 0 ≤ D₁) (w₀ : 0 ≤ W) :
    H₁+D₁+W ≤ cascadeOnInterval B k H₁ D₁ W := le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [amp_oneOnInterval B]))

end Frame
end
end CoulombR3.Section3.Anchor
