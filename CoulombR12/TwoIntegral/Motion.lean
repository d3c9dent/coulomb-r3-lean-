import CoulombR12.TwoIntegral.Continuous

/-! Signed-time motion for both actual comparison paths, including the negative free segment. -/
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

lemma run_deriv (pn : 0 < N) (ht : t ∈ Icc 0 I.T) (R s : ℝ) (z : Pair) :
    let Y := Anchor.runOnInterval I N R s z
    HasDerivAt (fun u => (Y u).1.1) (Y t).1.2 t ∧
      HasDerivAt (fun u => (Y u).2.1) (Y t).2.2 t := by
  have d := (truncate pn (th_posOnInterval I pn R)).derivOnInterval s z ht
  have a := (ContinuousLinearMap.fst ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  have b := (ContinuousLinearMap.snd ℝ PhasePoint PhasePoint).hasFDerivAt.comp_hasDerivAt t d
  simp only [Anchor.runOnInterval,dite_eq_left pn]
  exact ⟨(ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t a,
    (ContinuousLinearMap.fst ℝ R3 R3).hasFDerivAt.comp_hasDerivAt t b⟩

lemma coupled (F : FlowData a σ) (pn : 0 < N) (R s : ℝ) (z : Pair) :
    Moves (Monitor.clock F) (fun t => (followOnInterval F.extended N R s z t).1) ∧
      Moves (Monitor.clock F) (fun t => (followOnInterval F.extended N R s z t).2) := by
  have c : Continuous (followOnInterval F.extended N R s z) :=
    (follow_cont F.extended N R).comp (f:=fun t : ℝ => ((s,z),t))
      (continuous_const.prodMk continuous_id)
  have g t (ht : t ≤ 0) :
      followOnInterval F.extended N R s z t = (Restoration.castPin t (Anchor.runOnInterval F.extended N R s z 0).1,
        Restoration.castPin t (Anchor.runOnInterval F.extended N R s z 0).2) := by
    rw [follow_atOnInterval (ht.trans F.extended.hT.le)]
    simp only [PinMoment.pin,max_eq_right ht ]
  exact ⟨Residence.moves_cast (Y:=fun t => (Anchor.runOnInterval F.extended N R s z t).1) c.fst.continuousOn
      (fun t ht => congrArg Prod.fst (follow_eq (I:=F.extended) ht _ _ _ _))
      (fun t ht => (run_deriv (I:=F.extended) pn ht R s z).1)
      (fun t ht => congrArg Prod.fst (g t ht)),
    Residence.moves_cast (Y:=fun t => (Anchor.runOnInterval F.extended N R s z t).2) c.snd.continuousOn
      (fun t ht => congrArg Prod.snd (follow_eq (I:=F.extended) ht _ _ _ _))
      (fun t ht => (run_deriv (I:=F.extended) pn ht R s z).2)
      (fun t ht => congrArg Prod.snd (g t ht))⟩

end
end CoulombR12.TwoIntegral
