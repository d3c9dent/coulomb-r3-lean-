import CoulombR12.GapDetails.Tests
import CoulombR12.CycleTime.Extra

/-! Write the integrated Hilbert–Schmidt square with both observation variables and both absolute dates. A third gap may share one date. The span exponent is signed. -/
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

def transition (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ)
    (i : V) (t : V → ℝ) :=
  gram volume (adjoint (smooth K (Z i (t i)) (p i) (q i)))
    (adjoint (smooth K (Z i (t (c.after i))) (p (c.after i)) (q (c.after i))))

def integral (c : Circuit V) (K : Set PhasePoint) (Z : V → Motion) (p q : V → ℝ)
    (i : V) (G : Set (V → ℝ)) :=
  ∫⁻ t in G, ∫⁻ x, ∫⁻ y, (transition c K Z p q i t (x,y))^2

theorem square (a : CycleTime.Ready c K Z p q J D C G) (i : V) :
    integral c K Z p q i G = CycleBox.slice c K Z p q i (volume.restrict G) := by
  apply setLIntegral_congr_fun a.meas
  intro t ht
  exact CycleTrace.overlap volume volume
    (smooth_m a.mkSet (a.mp t ht i i).measurable)
    (smooth_m a.mkSet (a.mp t ht (c.after i) i).measurable)

def coefficient (J C : ℝ) (n : ℕ) := 2*(2*C)^(n-3)*J*C

theorem power (c : Circuit V) (q J : V → ℝ) (C : ℝ) (dp : 0 < D) (i : V) :
    CycleTime.size c q J D C i * C =
      coefficient (J i) C (Fintype.card V) * D^((Fintype.card V:ℤ)-4) /
        (q i*q (c.after i))^3 := by
  have s := c.size
  rw [show (Fintype.card V:ℤ)-4 = ((Fintype.card V-3:ℕ):ℤ)-1 by omega,
    zpow_sub₀ dp.ne',zpow_natCast,zpow_one]
  unfold CycleTime.size CycleTime.base CycleTime.speed coefficient
  rw [←mul_assoc (2:ℝ) C D,mul_pow]
  ring

theorem gains (a : CycleTime.Ready c K Z p q J D C G) (ne : k ≠ i)
    (dp : 0 < d) (lower : ∀ t ∈ G, D ≤ Lag.gap c t i)
    (floor : ∀ t ∈ G, d*D ≤ Lag.gap c t k)
    (extra : ∀ t ∈ G, Lag.gap c t k ≤ C*(d*D)) :
    let H := fun j => coefficient (J j) C (Fintype.card V) * D^((Fintype.card V:ℤ)-4) /
      (q j*q (c.after j))^3
    integral c K Z p q i G ≤ ENNReal.ofReal (H i) ∧
    integral c K Z p q i G ≤ ENNReal.ofReal (H i * d) ∧
    integral c K Z p q k G ≤ ENNReal.ofReal (H k / d^2) := by
  dsimp only
  rw [square a i,square a k,←power c q J C a.dp i,←power c q J C a.dp k]
  exact ⟨a.ordinary i lower,a.large ne dp lower extra,a.free k dp floor extra⟩

end
end CoulombR12.GapDetails
