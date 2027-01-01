import CoulombR3.Section3.AnchorHeight
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorEnergy

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorHeight to the whole interval.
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
variable {x y : Pair} {X : ℝ → Pair} {F : Cut N ρ} {p₀ p₁' : PhasePoint}

lemma slopeOnInterval (p : 0 < N) (B : CoulombR12.IntervalBackground) (t : ℝ) (x : Pair) :
    ‖workOnInterval B t x / (2 * height N x)‖ ≤ 2*B.Emax := by
  have u : 0 < height N x := Real.sqrt_pos.mpr (hpos p x)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by positivity : 0 < 2 * height N x)]
  apply (div_le_iff₀ (by positivity)).mpr
  obtain ⟨m,l⟩ := speeds p x
  apply (abs_add_le ..).trans
  have w (z : PhasePoint) (h : ‖z.2‖ ≤ 2 * height N x) :
      |inner ℝ z.2 (B.E t z.1)| ≤ 2 * height N x * B.Emax :=
    (abs_real_inner_le_norm ..).trans (mul_le_mul h (B.hE_bound_global ..)
      (norm_nonneg _) (by positivity))
  linarith only [w x.1 m,w x.2 l]

lemma height_changeOnInterval (p : 0 < N) (d : ∀ u ∈ uIcc s t, DifferentialOnInterval B N X u)
    (ne : ∀ u ∈ uIcc s t, 0 < ‖sep (X u)‖) :
    ‖height N (X t) - height N (X s)‖ ≤ 2*B.Emax * |t-s| :=
  (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun u => height N (X u)) (f':=fun u => workOnInterval B u (X u) / (2*height N (X u)))
    (fun u h => (((energy_derivOnInterval (d u h) (ne u h)).const_add 1).sqrt
      (hpos p (X u)).ne').hasDerivWithinAt)
    (fun u _ => slopeOnInterval p _ u _) left_mem_uIcc right_mem_uIcc

end
end CoulombR3.Section3.Anchor
