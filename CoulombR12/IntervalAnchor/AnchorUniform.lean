import CoulombR3.Section3.AnchorUniform
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.KickFree
import CoulombR12.IntervalAnchor.KickResidual
import CoulombR12.IntervalAnchor.LagMotion

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorUniform to the whole interval.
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

lemma smooth_boundedOnInterval (fld : Kick.FieldOnInterval B L) (z : PhasePoint) (ht : t ∈ Kick.spanOnInterval B) :
    ‖Lag.moveOnInterval B L t z‖ ≤ 2*‖Lag.moveOnInterval B L 0 z‖+B.L0 := by
  let X : RoughLeg (Kick.spanOnInterval B) L.value 0 :=
    RoughLeg.ofSpatialFlow L (Kick.zeroOnInterval B) integrableOn_zero z
  have a := Kick.zeroOnInterval B
  rw [Lag.move_atOnInterval ht,Lag.move_atOnInterval a]
  change ‖Kick.pathOnInterval X t‖ ≤ 2*‖Kick.pathOnInterval X 0‖+B.L0
  have d (s) (hs : s ∈ Kick.spanOnInterval B) : |s-0| ≤ 1 := by
    rw [sub_zero,abs_le]; constructor <;> linarith [hs.1,hs.2,B.hTbar_le,B.hT_le_one]
  have v (s) (hs : s ∈ Kick.spanOnInterval B) : ‖X.v s‖ ≤ ‖Kick.pathOnInterval X 0‖+B.L0 := by
    refine (norm_le_norm_sub_add (X.v s) (X.v 0)).trans ?_
    rw [X.v_equation _ a _ hs,add_comm]
    refine add_le_add (norm_snd_le (Kick.pathOnInterval X 0)) ?_
    simp only [Pi.zero_apply,add_zero]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun r _ => (L.value_bound _ _).trans_eq fld.bound)).trans
        (mul_le_of_le_one_right B.hL0 (d _ hs))
  refine max_le ?_ ((v t ht).trans (by linarith [norm_nonneg (Kick.pathOnInterval X 0)]))
  have g := norm_le_norm_sub_add (X.x t) (X.x 0)
  rw [X.x_equation _ a _ ht] at g
  refine g.trans ((add_le_add
    ((intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s m => v s (uIcc_subset_Icc a ht (uIoc_subset_uIcc m)))).trans
        (mul_le_of_le_one_right (add_nonneg (norm_nonneg _) B.hL0) (d _ ht)))
    (norm_fst_le (Kick.pathOnInterval X 0))).trans_eq ?_)
  ring

end Frame
end
end CoulombR3.Section3.Anchor
