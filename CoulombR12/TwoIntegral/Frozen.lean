import CoulombR12.TwoIntegral.Motion

/-! Free initial phases outside the contracted pair. -/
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

open Anchor
variable {X₀ : ℝ → Pair}

def frozen (F : FlowData a σ) (i j : V) (m : Continuous X₀) :
    Scene (Monitor.clock F) V where
  field := F.field
  vol := ShortTwo.preserves F
  view x z t := if x = i then (X₀ t).1 else if x = j then (X₀ t).2
    else path (Monitor.clock F) F.field z t
  borel x := by
    by_cases u : x = i
    · simp only [u,ite_true]
      exact m.fst.measurable.comp measurable_snd
    by_cases v : x = j
    · simp only [ite_eq_right u,ite_eq_left v]
      exact m.snd.measurable.comp measurable_snd
    simp only [ite_eq_right u,ite_eq_right v]
    exact (ShortRank.Model.allFree (ShortTwo.preserves F) V).borel x
  cont x z := by
    by_cases u : x = i
    · simp only [u,ite_true]
      exact m.fst.continuousOn
    by_cases v : x = j
    · simp only [ite_eq_right u,ite_eq_left v]
      exact m.snd.continuousOn
    simp only [ite_eq_right u,ite_eq_right v]
    exact (Residence.free _ _ z).cont

def rest (i j : V) := ({i,j} : Finset V)ᶜ

lemma mem_rest : x ∈ rest i j ↔ x ≠ i ∧ x ≠ j := by simp [rest]

lemma free_on (F : FlowData a σ) (i j : V) (m : Continuous X₀) :
    ∀ x ∈ rest i j, (frozen F i j m).view x = path (Monitor.clock F) F.field := by
  intro x h
  have t := mem_rest.mp h
  funext z t'
  simp only [frozen,ite_eq_right t.1,ite_eq_right t.2]

lemma paths (F : FlowData a σ) (i j : V) (m : Continuous X₀)
    (mv : Moves (Monitor.clock F) (fun t => (X₀ t).1) ∧
      Moves (Monitor.clock F) (fun t => (X₀ t).2)) (J : V → PhasePoint) :
    ∀ x, Moves (Monitor.clock F) ((frozen F i j m).lines J x) := by
  intro x
  by_cases u : x = i
  · simp only [ShortRank.Scene.lines,frozen,u,ite_true]
    exact mv.1
  by_cases v : x = j
  · simp only [ShortRank.Scene.lines,frozen,ite_eq_right u,ite_eq_left v]
    exact mv.2
  rw [ShortRank.Scene.lines,free_on F i j m x (mem_rest.mpr ⟨u,v⟩)]
  exact Residence.free _ _ _

end
end CoulombR12.TwoIntegral
