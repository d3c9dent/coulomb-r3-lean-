import CoulombR3.Section3.AnchorTruth
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorApprox
import CoulombR12.IntervalAnchor.AnchorEquations

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorTruth to the whole interval.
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
namespace ApproxOnInterval
variable (a₁ : ApproxOnInterval B N S 0 Z₁) (a₂ : ApproxOnInterval B N S Y₀ Z₂)
include a₁ a₂ in

lemma respond (p : 0 < N) (hs : s ∈ Icc 0 S) (ht : t ∈ Icc 0 S)
    (hold : ∀ w ∈ uIcc s t, ‖sep (Z₁ w)-sep (Z₂ w)‖ ≤ ‖sep (Z₂ w)‖/2) :
    Response s t (fun u => strengthOnInterval B N (Z₂ u)) (fun u => pos (Z₁ u)-pos (Z₂ u))
      (fun u => speed (Z₁ u)-speed (Z₂ u)) Y₀ := by
  have sub := uIcc_subset_Icc hs ht
  have c := (a₂.c.fst.fst.sub a₂.c.snd.fst).norm
  have y : ContinuousOn (fun u => strengthOnInterval B N (Z₂ u)) (Icc 0 S) :=
    continuousOn_const.add (continuousOn_const.mul
      ((continuousOn_const.mul (c.pow 3)).inv₀ (fun t m => (mul_pos p (pow_pos (a₂.nz _ m) 3)).ne')))
  have v₁ := speed_cont a₁.c
  have v₂ := speed_cont a₂.c
  have l := drift_contOnInterval a₁.c a₁.fit a₁.nz N
  have h := drift_contOnInterval a₂.c a₂.fit a₂.nz N
  refine ⟨((v₁.sub v₂).mono sub).intervalIntegrable,(y.mono sub).intervalIntegrable,
    fun _ _ => by unfold strengthOnInterval;positivity [B.hL0],?_,
    fun u => driftOnInterval B N u (Z₁ u)-driftOnInterval B N u (Z₂ u),
    ((l.sub h).mono sub).intervalIntegrable,
    fun w m => drift_lipOnInterval p (a₂.nz _ (sub m)) (hold w m) _ _,?_⟩
  · intro u hu v hv
    have r := uIcc_subset_Icc (sub hu) (sub hv)
    rw [sub_sub_sub_comm,a₁.dx _ (sub hu) _ (sub hv),a₂.dx _ (sub hu) _ (sub hv),
      intervalIntegral.integral_sub (v₁.mono r).intervalIntegrable (v₂.mono r).intervalIntegrable]
  intro v hv
  have q := uIcc_subset_Icc hs (sub hv)
  have j := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (a₁.dv _ hs _ (sub hv)) (norm_nonneg _)))
  dsimp only
  rw [intervalIntegral.integral_sub (l.mono q).intervalIntegrable (h.mono q).intervalIntegrable,
    sub_sub_sub_comm (speed (Z₁ v)) (speed (Z₂ v)),j,sub_sub_sub_cancel_left,norm_sub_rev]
  exact a₂.dv _ hs _ (sub hv)

end ApproxOnInterval
end
end CoulombR3.Section3.Anchor
