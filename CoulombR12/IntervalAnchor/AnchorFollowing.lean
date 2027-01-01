import CoulombR3.Section3.AnchorFollowing
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorBarrier
import CoulombR12.IntervalAnchor.AnchorMotion

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorFollowing to the whole interval.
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
variable {Z₁ Z₂ : ℝ → Pair} {I₁ : Set ℝ} {z₁ : R3} {Δ : ℝ}
variable (size : P.N = n) (profile : U.fits e G₁) (fit : P.t₁ ≤ B.T)

lemma freeOnInterval (ht : t ∈ Icc (-B.Tbar) P.t₁) (fit : P.t₁ ≤ B.T)
    (x : Pair) (s : ℝ) (R : ℝ) (e : LocalEdge P) :
    ‖followOnInterval B n R s x t - actualPair P e t‖ ≤
      2 * ‖runOnInterval B n R s x (pin t) - recorded P e.left e.right (pin t)‖ := by
  have l : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  rw [follow_atOnInterval (ht.2.trans fit),actualPair,actual,actual,Prod.mk_sub_mk,←cast_sub,←cast_sub]
  let y := runOnInterval B n R s x (pin t) - recorded P e.left e.right (pin t)
  exact max_le ((cast_one l y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (by norm_num)))
    ((cast_one l y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (by norm_num)))

end
end CoulombR3.Section3.Anchor
