import CoulombR12.SeedMass.Cost
import CoulombR12.Graph.Law

/-! The adjacent-edge seed from a physical local test, with the final graph weights including marked pairs. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.SeedMass
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 SimpleGraph Sync Reduction
open Passages Marks Graph
set_option synthInstance.maxSize 8192
variable {V : Type} [Fintype V] {G : SimpleGraph V} {w v : Sym2 V → ℝ}
    {k : ℕ} {N : ℝ} {J : G.Subgraph}

variable {n : ℕ} {P : GroupSystem n}
theorem from_physical {B : VlasovBackground} {Ω : Type*} [MeasurableSpace Ω]
    {S : CharacteristicSample B n Ω} {ω : Ω} {s : ℝ}
    (hP : IsPhysicalSystem B S ω s P)
    (state : ∀ i, ‖(S.Z i ω).1‖ + ‖(S.Z i ω).2‖ ≤ B.C0)
    {u : Settings} {Λ : Finset ℝ} (β : ℝ) (hn : 3 ≤ n)
    (log : u.A*(2*B.C0+1)^2*Real.log P.N ≤ P.N^(1/5:ℝ))
    {D : SimpleGraph (Fin n)}
    (groups : ∀ U : Finset (Fin n), IsUnionOfOneOrTwoStrongComponents D U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (p : LocalTestParams) (e f : LocalEdge P) (hit : LocalHit p B.T u.Tbar u.A e f)
    (adj : e.Adj f) (k : ℕ)
    (before : Before B P u.Tbar u.A u.ψ u.ε Λ) :
    let g := Graph.sums B u (labels hn hP.2.2.2.2.2.2.1) P.t₁
    ∃ I : (⊤ : SimpleGraph (Fin n)).Subgraph, Seed P.N g k I ∧
      edges I = {s(e.left,e.right),s(f.left,f.right)} ∧
      (∑ i ∈ edges I, max 0 (-(Real.log (g i) / Real.log P.N))) ≤ 6/5 := by
  intro g
  obtain ⟨I,s₁,ij⟩ := from_local hP state u.tp u.ap hn log groups p e f hit adj k
  have setup : Graph.Setup P := ⟨before.h0,before.three⟩
  have a : Seed P.N g k I :=
    enlarge (by linarith [setup.n₃]) s₁ (fun i _ => setup.physical before _)
  exact ⟨I,a,ij,actual a⟩

end
end CoulombR12.SeedMass
