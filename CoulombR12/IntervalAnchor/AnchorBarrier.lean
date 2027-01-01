import CoulombR3.Section3.AnchorBarrier
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorEnergy
import CoulombR12.IntervalAnchor.AnchorForce
import CoulombR12.IntervalAnchor.AnchorHeight
import CoulombR12.IntervalAnchor.AnchorTrajectory

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorBarrier to the whole interval.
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

def capOnInterval (B : CoulombR12.IntervalBackground) (R : ℝ) := 2*R + 2*B.Emax

def thresholdOnInterval (B : CoulombR12.IntervalBackground) (N R : ℝ) := N⁻¹ / (1 + capOnInterval B R ^ 2)

lemma th_posOnInterval (B : CoulombR12.IntervalBackground) (p : 0 < N) (R : ℝ) :
    0 < thresholdOnInterval B N R := by unfold thresholdOnInterval; positivity

lemma awayOnInterval (p : 0 < N) (nz : 0 < ‖sep x‖) (h : height N x ≤ capOnInterval B R) :
    thresholdOnInterval B N R < ‖sep x‖ := by
  have l := pow_le_pow_left₀ (show 0 ≤ height N x from Real.sqrt_nonneg _) h 2
  rw [hsq p x,hamiltonian] at l
  have u : N⁻¹ * ‖sep x‖⁻¹ < 1+capOnInterval B R^2 := by
    nlinarith [sq_nonneg ‖x.1.2‖,sq_nonneg ‖x.2.2‖]
  rw [←div_eq_mul_inv,div_lt_iff₀ nz] at u
  rw [thresholdOnInterval,div_lt_iff₀ (by positivity),mul_comm]
  exact u

def runOnInterval (B : CoulombR12.IntervalBackground) (N R s : ℝ) (x : Pair) : ℝ → Pair :=
  if p : 0 < N then (truncate p (th_posOnInterval B p R)).solveOnInterval B s x else fun _ => x

lemma begin_atOnInterval (h : s ∈ Icc 0 B.T) (N R : ℝ) (x : Pair) : runOnInterval B N R s x s = x := by
  unfold runOnInterval
  split
  next p =>
    have e := (truncate p (th_posOnInterval B p R)).initialOnInterval B s x
    rwa [clock_eqOnInterval h] at e
  rfl

lemma durationOnInterval (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) : |t-s| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ht.1,hs.2,B.hT_le_one],by linarith [ht.2,hs.1,B.hT_le_one]⟩

lemma withinOnInterval (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T)
    (l : ∀ u ∈ uIcc s t, thresholdOnInterval B N R ≤ ‖sep (runOnInterval B N R s x u)‖) :
    height N (runOnInterval B N R s x t) ≤ capOnInterval B R := by
  have d : ∀ u ∈ uIcc s t, DifferentialOnInterval B N (runOnInterval B N R s x) u := by
    simp only [runOnInterval,dite_eq_left x₀.pn] at l ⊢
    exact fun u hu => exact_atOnInterval _ _ (uIcc_subset_Icc hs ht hu) (l _ hu)
  have h := height_changeOnInterval x₀.pn d (fun _ m => (th_posOnInterval B x₀.pn _).trans_le (l _ m))
  rw [begin_atOnInterval hs,Real.norm_eq_abs] at h
  unfold capOnInterval
  linarith [x₀.energy,le_abs_self (height N (runOnInterval B N R s x t) - height N x),
    mul_le_of_le_one_right B.hEmax (durationOnInterval hs ht)]

lemma stayOnInterval (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) :
    ∀ t ∈ Icc 0 B.T, thresholdOnInterval B N R < ‖sep (runOnInterval B N R s x t)‖ := by
  have c : ContinuousOn (runOnInterval B N R s x) (Icc 0 B.T) := by
    simp only [runOnInterval,dite_eq_left x₀.pn]
    exact (Cut.pathOnInterval _ _ _ _).mono (fun _ h => Cut.insideOnInterval h)
  have v := (c.fst.fst.sub c.snd.fst).norm
  have h : ContinuousOn (fun t => thresholdOnInterval B N R - ‖sep (runOnInterval B N R s x t)‖)
      (Icc 0 B.T) := continuousOn_const.sub v
  intro y hy
  apply sub_neg.mp
  refine bootstrap hs h ?_ ?_ y hy
  · rw [begin_atOnInterval hs]
    exact sub_neg.mpr (awayOnInterval x₀.pn x₀.away (x₀.energy.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) B.hEmax))))
  intro t ht u
  have v : ∀ y ∈ uIcc s t, thresholdOnInterval B N R ≤ ‖sep (runOnInterval B N R s x y)‖ :=
    fun y m => sub_nonpos.mp (u y m)
  exact sub_neg.mpr (awayOnInterval x₀.pn ((th_posOnInterval B x₀.pn R).trans_le (v _ right_mem_uIcc))
    (withinOnInterval x₀ hs ht v))

end
end CoulombR3.Section3.Anchor
