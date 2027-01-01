import CoulombR12.IntervalDetails.Factor
import CoulombR12.Excisions.Window

/-! The two window rules integrate against every dominated rough pin law with finite mass bound, with the interval length kept outside the coefficient. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

open Excisions (dates coeff)

def constant (A : Graph.Settings) (N R : ℝ) (D M : ℝ≥0∞) :=
  ENNReal.ofReal (A.A*Real.log N) * (D * coeff 0 0 R * ENNReal.ofReal 5) + M

theorem integrated {ρ : Measure RoughPin} {R : ℝ} {D C₀ : ℝ≥0∞}
    (dom : Excisions.Density ρ D R) (rp : 0 < R) (bound : ρ univ ≤ C₀)
    (A : Graph.Settings) (p : LocalTestParams) (N s : ℝ) :
    ∫⁻ y : RoughPin, ENNReal.ofReal (factor A p N s y.1) ∂ρ ≤
      constant A N R D C₀ * ENNReal.ofReal (span N p) := by
  let E := dates s (5*span N p)
  let a := ENNReal.ofReal (A.A*Real.log N)
  let h := ENNReal.ofReal (span N p)
  have m : MeasurableSet E := measurable_fst measurableSet_Icc
  have v : Measurable (E.indicator fun _ => a) := measurable_const.indicator m
  have u : ∀ y : RoughPin, ENNReal.ofReal (factor A p N s y.1) ≤
      E.indicator (fun _ => a) y + h := by
    intro y
    unfold factor
    refine ENNReal.ofReal_add_le.trans ?_
    have eq : y ∈ E ↔ |y.1-s| ≤ 5*span N p := by
      change y.1 ∈ Icc _ _ ↔ _
      rw [mem_Icc,abs_le]
      constructor <;> rintro ⟨x,z⟩ <;> constructor <;> linarith only [x,z]
    by_cases g : y ∈ E
    · rw [indicator_of_mem g,ite_eq_left (eq.mp g)]
    rw [indicator_of_notMem g,ite_eq_right (mt eq.mpr g),ENNReal.ofReal_zero]
  refine (lintegral_mono u).trans ?_
  rw [lintegral_add_left v,lintegral_indicator_const m,lintegral_const]
  have z := Excisions.date dom rp 0 0 (5*span N p) s
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5)] at z
  refine (add_le_add (mul_le_mul_right z a) (mul_le_mul_right bound h)).trans_eq ?_
  dsimp only [constant,a,h]
  ring

end
end CoulombR12.IntervalDetails
