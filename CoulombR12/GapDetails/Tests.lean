import CoulombR12.OccupiedCycle.Span
import CoulombR12.Kernels.Square

/-! Identify the cycle product with the original phase-window kernels. The auxiliary inverse-square kernel uses the same normalization. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.GapDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleTrace CycleBox Returns
open CycleIntegral (orbits)
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j k : V}
    {a T C R D d h r u l b : ℝ} {K : Set PhasePoint}
    {F : FlowData a T} {Z : V → Motion} {p q J t : V → ℝ} {G : Set (V → ℝ)}
    {z : V → PhasePoint}

theorem atom (C p q : ℝ) (X Y : ℝ → PhasePoint) (s : ℝ) :
    Spread.atom C p q (X s - Y s) =
      WIntegrand C p q (fun t => (X t).1) (fun t => (X t).2)
        (fun t => (Y t).1) (fun t => (Y t).2) s := by
  simp only [Spread.atom,Set.indicator,box_mem,Prod.fst_sub,Prod.snd_sub,WIntegrand]

theorem product (c : Circuit V) (C : ℝ) (inK : ∀ i, z i ∈ K) :
    OccupiedCycle.product c K Z C p q t z =
    ∏ i, WIntegrand C (p i) (q i)
      (fun s => (Z i s (z i)).1) (fun s => (Z i s (z i)).2)
      (fun s => (Z (c.pred i) s (z (c.pred i))).1)
      (fun s => (Z (c.pred i) s (z (c.pred i))).2) (t i) := by
  have m : z ∈ Set.pi univ (fun _ => K) := fun i _ => inK i
  rw [OccupiedCycle.product,Set.indicator_of_mem m]
  exact Finset.prod_congr rfl fun i _ => atom C (p i) (q i)
    (fun s => Z i s (z i)) (fun s => Z (c.pred i) s (z (c.pred i))) (t i)

theorem tests (C p q b l : ℝ) (X Y : ℝ → PhasePoint) (I : Set ℝ) :
    WTest I C p q (fun t => (X t).1) (fun t => (X t).2)
        (fun t => (Y t).1) (fun t => (Y t).2) =
      (∫⁻ t in I, Spread.atom C p q (X t - Y t)) ∧
    BTest I b l (fun t => (X t).1) (fun t => (Y t).1) =
      ENNReal.ofReal (l / b) *
        ∫⁻ t in I, ENNReal.ofReal (((l + ‖(X t).1-(Y t).1‖)^2)⁻¹) := by
  refine ⟨?_,rfl⟩
  exact lintegral_congr fun t => (atom C p q X Y t).symm

end
end CoulombR12.GapDetails
