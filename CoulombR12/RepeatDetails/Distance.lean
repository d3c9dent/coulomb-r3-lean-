import CoulombR12.RepeatDetails.Support

/-! The sharp square-root radius and the negative-date convention for the second visit on the actual physical trajectory. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RepeatDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)

open TreeVolume (here)
open VelocityTest (on_interval)
open PinMoment (pin)
variable {N R : ℝ}

def width (N : ℝ) := Real.sqrt (N^(-(1/2:ℝ))) * N^((1:ℝ)/2000)

theorem square (np : 0 < N) :
    width N ^ 2 = target N ∧ width N = N^(-(1/4:ℝ)+1/2000) := by
  constructor
  · rw [width,target,mul_pow,Real.sq_sqrt (by positivity),←Real.rpow_mul_natCast np.le]
    congr 2;push_cast;ring
  rw [width,Real.sqrt_eq_rpow,←Real.rpow_mul np.le,←Real.rpow_add np]
  congr 1;ring

theorem point (nn : 1 ≤ N) (pay : B.r i j s * B.qScale i j s ≤ target N) :
    B.r i j s ≤ width N ∧ width N ≤ N^(-(1/5:ℝ)) := by
  obtain ⟨sqw,eq⟩ := square (zero_lt_one.trans_le nn)
  have r : 0 ≤ B.r i j s := norm_nonneg _
  have l : 0 ≤ width N := eq.symm ▸ Real.rpow_nonneg (zero_le_one.trans nn) _
  have u : width N ≤ 1 := by rw [eq];exact Real.rpow_le_one_of_one_le_of_nonpos nn (by norm_num)
  refine ⟨?_,eq.le.trans (Real.rpow_le_rpow_of_exponent_le nn (by norm_num))⟩
  rw [←sqw] at pay
  unfold GroupSystem.qScale at pay
  rcases min_choice (1:ℝ) (B.r i j s+‖B.vRel i j s‖+(Real.sqrt (B.N*B.r i j s))⁻¹) with g|g
  · rw [g,mul_one] at pay
    exact pay.trans (by nlinarith)
  rw [g] at pay
  have a : 0 ≤ (Real.sqrt (B.N*B.r i j s))⁻¹ := by positivity
  nlinarith [mul_nonneg r (norm_nonneg (B.vRel i j s)),mul_nonneg r a]

include tr in
theorem actual (bd : Binned.Bound F w A B) (out₁ : Outbound F A B)
    (ht : s ∈ Icc (-A.Tbar) T)
    (hit : B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁) :
    ∃ t ∈ (e.omega T A.Tbar A.A).support, t ∈ Icc (-A.Tbar) B.t₁ ∧
      VelocityTest.lag n < |t-s| ∧ Pins.scaleAt e t ≤ target n ∧
      B.r e.left e.right (pin t) ≤ width n ∧ width n ≤ (n:ℝ)^(-(1/5:ℝ)) ∧
      ‖(TreeVolume.actual B e.left t).1-(TreeVolume.actual B e.right t).1‖ ≤
        (1+spanR F.base w.β)*width n := by
  obtain ⟨t,l,m,u,g⟩ := choose tr out₁ ht hit
  refine ⟨t,m,⟨(neg_le_neg (min_le_left ..)).trans l.1,l.2⟩,u,g,?_⟩
  have eq : min (max t 0) B.t₁ = pin t := min_eq_left (max_le l.2 tr.pos.le)
  unfold Pins.scaleAt at g
  rw [eq] at g
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨a,b⟩ := point nn g
  exact ⟨a,b,(Repeated.actual_spread tr bd l).trans
    (mul_le_mul_of_nonneg_left a (by linarith [(boundsR F.base w.β).1]))⟩

end
end CoulombR12.RepeatDetails
