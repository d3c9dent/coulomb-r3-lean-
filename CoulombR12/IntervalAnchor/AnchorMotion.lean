import CoulombR3.Section3.AnchorMotion
import CoulombR12.Convergence.Background
import CoulombR12.IntervalAnchor.AnchorBarrier
import CoulombR12.IntervalAnchor.AnchorEnergy
import CoulombR12.IntervalAnchor.AnchorForce
import CoulombR12.IntervalAnchor.AnchorTrajectory
import CoulombR12.IntervalAnchor.KickResidual

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorMotion to the whole interval.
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

def followOnInterval (B : CoulombR12.IntervalBackground) (N R s : ℝ) (x : Pair) (t : ℝ) : Pair :=
  let u := runOnInterval B N R s x (clockOnInterval B t)
  (castPin t u.1,castPin t u.2)

lemma follow_atOnInterval (ht : t ≤ B.T) (N R s : ℝ) (x : Pair) :
    followOnInterval B N R s x t = (castPin t (runOnInterval B N R s x (pin t)).1,castPin t (runOnInterval B N R s x (pin t)).2) := by
  rw [followOnInterval,clockOnInterval,max_comm,min_eq_right (max_le ht B.hT.le)]
  rfl

lemma exact_runOnInterval (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    DifferentialOnInterval B N (runOnInterval B N R s x) t := by
  have l := stayOnInterval x₀ hs t ht
  simp only [runOnInterval,dite_eq_left x₀.pn] at l ⊢
  exact exact_atOnInterval _ _ ht l.le

lemma norm_travelOnInterval {f g : ℝ → R3} (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T)
    (d : ∀ t ∈ Icc 0 B.T, HasDerivAt f (g t) t)
    (v : ∀ t ∈ Icc 0 B.T, ‖g t‖ ≤ M) (nn : 0 ≤ M) : ‖f t‖ ≤ ‖f s‖+M := by
  have h := (convex_Icc (0:ℝ) B.T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (f':=g) (fun t h => (d t h).hasDerivWithinAt) v hs ht
  exact (norm_le_norm_sub_add _ (f s)).trans (by
    rw [add_comm]; exact add_le_add le_rfl
      (h.trans (mul_le_of_le_one_right nn (durationOnInterval hs ht))))

lemma bounded_runOnInterval (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Icc 0 B.T) :
    ‖runOnInterval B N R s x t‖ ≤ R+2*capOnInterval B R := by
  have rc := (zero_le_one' ℝ).trans x₀.big
  have nn : 0 ≤ 2*capOnInterval B R := by unfold capOnInterval;positivity [B.hEmax]
  have v (t : ℝ) (h : t ∈ Icc 0 B.T) :=
    mul_le_mul_of_nonneg_left (withinOnInterval x₀ hs h
      (fun u m => (stayOnInterval x₀ hs u (uIcc_subset_Icc hs h m)).le)) (by norm_num : (0:ℝ) ≤ 2)
  have l (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn _).1.trans (v t h)
  have r (t) (h : t ∈ Icc 0 B.T) := (speeds x₀.pn _).2.trans (v t h)
  have u := norm_travelOnInterval hs ht (fun _ m => (exact_runOnInterval x₀ hs m).x₁) l nn
  have w := norm_travelOnInterval hs ht (fun _ m => (exact_runOnInterval x₀ hs m).x₂) r nn
  rw [begin_atOnInterval hs] at u w
  refine max_le (max_le ?_ ((l _ ht).trans (le_add_of_nonneg_left rc)))
    (max_le ?_ ((r _ ht).trans (le_add_of_nonneg_left rc)))
  · exact u.trans (add_le_add ((norm_fst_le x.1).trans ((norm_fst_le x).trans x₀.phase)) le_rfl)
  exact w.trans (add_le_add ((norm_fst_le x.2).trans ((norm_snd_le x).trans x₀.phase)) le_rfl)

def phaseCapOnInterval (B : CoulombR12.IntervalBackground) (R : ℝ) := 2*(R+2*capOnInterval B R)

theorem bounded_followOnInterval (x₀ : Init N R x) (hs : s ∈ Icc 0 B.T) (ht : t ∈ Kick.spanOnInterval B) :
    ‖followOnInterval B N R s x t‖ ≤ phaseCapOnInterval B R := by
  have l : -1 ≤ t := by linarith [ht.1,B.hTbar_le,B.hT_le_one]
  have u := bounded_runOnInterval x₀ hs (clock_memOnInterval B t)
  exact max_le ((cast_one l _).trans (mul_le_mul_of_nonneg_left
    ((norm_fst_le _).trans u) (by norm_num)))
    ((cast_one l _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans u) (by norm_num)))

end
end CoulombR3.Section3.Anchor
