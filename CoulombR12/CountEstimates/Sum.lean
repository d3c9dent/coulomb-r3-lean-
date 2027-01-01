import CoulombR12.CountEstimates.Prescribed
import CoulombR3.Section3.CountTheorem

/-! The precise ceiling and floor in the stamped tree sum. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CountEstimates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}

variable (setup : Graph.Setup P) (date : 0 ≤ P.t₁) (slot : i ≤ w.g)
open Chords (available)
set_option maxRecDepth 4096

open Counting
attribute [local irreducible] Counting.sizeMass Counting.treeMass

/-- Lemma l:treesum with the exact upper cutoff, m = ⌈log N⌉, and
one constant for every value of the small size parameter c. -/
theorem lemma_treesum {z : ℝ} (hz : 0 < z) (U : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N c : ℝ, 3 ≤ N → 0 ≤ c → c ≤ 1 →
      ∑ j ∈ Finset.Icc 1 ⌊1+100*c*Real.log N⌋₊, z^j / j.factorial *
        sizeMass (blockCount N) j U ≤ C := by
  obtain ⟨C,p,h⟩ := lemma_3_11_treesum hz U
  refine ⟨C,p,?_⟩
  intro N c hn hc l
  have hp := one_le_blockCount hn
  refine h (blockCount N) (⌊1+100*c*Real.log N⌋₊) hp ?_
  have a : Real.log N ≤ blockCount N := by unfold blockCount; exact Nat.le_ceil _
  have u := (log_pos_of_three_le hn).le
  have s : (1:ℝ) ≤ blockCount N := by exact_mod_cast hp
  have e : 1+100*c*Real.log N ≤ 101 * (blockCount N:ℝ) := by
    linarith [mul_le_mul_of_nonneg_right l u]
  have f : (⌊1+100*c*Real.log N⌋₊:ℝ) ≤ 101 * (blockCount N:ℝ) :=
    (Nat.floor_le (by positivity)).trans e
  exact_mod_cast f

end
end CoulombR12.CountEstimates
