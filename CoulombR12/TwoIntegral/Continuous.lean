import CoulombR12.TwoIntegral.Compatibility
import CoulombR12.IntervalAnchor.AnchorMotion
import CoulombR3.Section3.ResidenceWalk

/-! The comparison pair depends continuously on its initialization, absolute date and evaluation date. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open TreeVolume
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords hiding Model Scene
open TwoChords.CoreGraph SimpleGraph Section2.Sync
open TwoChords.Residence (base thin thick Moves)
open CoulombR3.Section4.Marginal (Free)
open VelocityTest Reduction
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open CoulombR12.ShortRank (Model Scene)
open CoulombR12.PairKernel (Admit Conclusion Regime Dyadic Speed Tight)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E C K H D Z M μ Q R d t W N : ℝ}
    {P : GroupSystem n} {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {X Y : ℝ → PhasePoint} {O : Set (Fin n)} {o : Option (LocalEdge P)}
    {V : Type} [Fintype V] [DecidableEq V] {G B : SimpleGraph V}
    {S : Finset V} {i j x y z : V} {u : V → Fin n}
    {L : V → ℝ → PhasePoint} {τ : Sym2 V → ℝ} {e f : Sym2 V}
    {J : V → PhasePoint} {gain : Bool}

open Anchor Anchor.Cut Restoration
attribute [local instance high] smulPair smulPhase
variable {I : IntervalBackground} {s ρ : ℝ}

variable (F : Cut N ρ)
lemma stability (B : IntervalBackground) (s u t : ℝ) (x y : Pair) :
    ‖F.solveOnInterval B s x (clockOnInterval B t) - F.solveOnInterval B u y (clockOnInterval B t)‖ ≤
      ‖x - F.solveOnInterval B u y (clockOnInterval B s)‖ * Real.exp (F.lipCOnInterval B) := by
  have i := insideOnInterval (clock_memOnInterval B s)
  have j := insideOnInterval (clock_memOnInterval B t)
  have eq := (F.flowOnInterval B u).restart (F.flowOnInterval B s) (insideOnInterval (clock_memOnInterval B u)) i (F.nonnegOnInterval B)
    (F.integralOnInterval B) (fun t _ => F.boundOnInterval B t) y j
  have h := (F.flowOnInterval B s).phase_lipschitz i (F.nonnegOnInterval B) (F.integralOnInterval B) (fun t _ => F.boundOnInterval B t)
    x (F.solveOnInterval B u y (clockOnInterval B s)) _ j
  unfold solveOnInterval at *
  rw [eq] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (F.nonnegOnInterval B) ?_)) (norm_nonneg _))
  have a := clock_memOnInterval B t
  have b := clock_memOnInterval B s
  exact abs_le.mpr ⟨by linarith [a.1,b.2,B.hT_le_one],by linarith [a.2,b.1,B.hT_le_one]⟩

lemma flow_joint (B : IntervalBackground) :
    Continuous (fun p : (ℝ × Pair) × ℝ => F.solveOnInterval B p.1.1 p.1.2 (clockOnInterval B p.2)) := by
  have path (s : ℝ) (x : Pair) : Continuous fun t => F.solveOnInterval B s x (clockOnInterval B t) :=
    (F.pathOnInterval B s x).comp_continuous (clock_contOnInterval B) (fun t => insideOnInterval (clock_memOnInterval B t))
  rw [continuous_iff_continuousAt]
  intro p
  let g := F.solveOnInterval B p.1.1 p.1.2
  have c : Continuous (fun q : (ℝ × Pair) × ℝ =>
      ‖q.1.2 - g (clockOnInterval B q.1.1)‖ * Real.exp (F.lipCOnInterval B)) :=
    (continuous_fst.snd.sub ((path _ _).comp continuous_fst.fst)).norm.mul continuous_const
  have z : Tendsto (fun q : (ℝ × Pair) × ℝ =>
      ‖q.1.2 - g (clockOnInterval B q.1.1)‖ * Real.exp (F.lipCOnInterval B)) (𝓝 p) (𝓝 0) := by
    simpa only [g,F.initialOnInterval,sub_self,norm_zero,zero_mul] using c.tendsto p
  have h := squeeze_zero_norm
    (fun q : (ℝ × Pair) × ℝ => stability F B q.1.1 p.1.1 q.2 q.1.2 p.1.2) z
  have v := h.add (((path p.1.1 p.1.2).comp continuous_snd).tendsto p)
  simpa only [ContinuousAt,Function.comp_apply,sub_add_cancel,zero_add] using v

lemma joint (B : IntervalBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => runOnInterval B N R p.1.1 p.1.2 (clockOnInterval B p.2)) := by
  by_cases h : 0 < N
  · simp only [runOnInterval,dite_eq_left h]
    exact flow_joint _ _
  simp only [runOnInterval,dite_eq_right h]
  exact continuous_fst.snd

lemma follow_cont (B : IntervalBackground) (N R : ℝ) :
    Continuous (fun p : (ℝ × Pair) × ℝ => followOnInterval B N R p.1.1 p.1.2 p.2) := by
  have c := joint B N R
  have m : Continuous fun p : (ℝ × Pair) × ℝ => min p.2 0 := continuous_snd.min continuous_const
  exact ((c.fst.fst.add (m.smul c.fst.snd)).prodMk c.fst.snd).prodMk
    ((c.snd.fst.add (m.smul c.snd.snd)).prodMk c.snd.snd)

lemma follow_eq (ht : t ∈ Icc 0 I.T) (N R s : ℝ) (x : Pair) :
    followOnInterval I N R s x t = runOnInterval I N R s x t := by
  simp only [followOnInterval,clock_eqOnInterval ht,cast_zero t ht.1]

end
end CoulombR12.TwoIntegral
