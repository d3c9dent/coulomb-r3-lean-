import CoulombR12.IndividualDetails.Neighbor

/-! Apply the two retained-neighbor estimates with different maximizing times. The prefix dependence is through the exact exponential at T and the maximum over adjacent edges. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.IndividualDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background
open scoped RealInnerProductSpace Interval
open Passages
variable {N k : ℕ} {P : GroupSystem k} {i j : Fin k} {F : Profile P i j}
  {B : VlasovBackground} {T Tbar A₀ L Θ R ℓ H M A β W γ ε s t : ℝ} {I : Set ℝ}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {D C U z L₁ L₂ : ℝ}

def price (B : VlasovBackground) (β D : ℝ) := 2*D + 2*(bulkK0 β:ℝ)*bulkTraceConst B β

theorem price_pos (B : VlasovBackground) (β : ℝ) (p : 0 < D) : 0 < price B β D := by
  have := bulkTraceConst_pos B β
  unfold price
  positivity

theorem trace_fee (au : A₀ ≤ 1) (lp : 1 ≤ L) (np : 0 < U) (wp : 0 ≤ W) :
    Real.sqrt (A₀*L*W/U) ≤ L*Real.sqrt (W/U) := by
  have lp' := zero_le_one.trans lp
  have sub : A₀*L ≤ L^2 := by rw [sq];gcongr; exact au.trans lp
  calc
    _ ≤ Real.sqrt (L^2*(W/U)) := by
      rw [←mul_div_assoc]
      gcongr
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg L),Real.sqrt_sq lp']

theorem both {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B N Ω}
    {ω : Ω} {P : GroupSystem N} {G : SimpleGraph (Fin N)}
    (hn : 3 ≤ N) (sys : IsPhysicalSystem B S ω s P) (ap : 0 < A₀) (au : A₀ ≤ 1)
    (tp : 0 < Tbar) (dp : 0 < D)
    (comp : ∀ i, (bulkStrongComponent G i).card ≤ bulkK0 β)
    (groups : ∀ U, IsUnionOfOneOrTwoStrongComponents G U →
      FormsBulkTestGroupOn B P s (bulkKStar β) U)
    (remainder : ∀ i A, IsBulkAdmissible G (bulkK0 β) i A → ∀ t ∈ Icc 0 s,
      ‖bulkRemainderIntegral B P i A t‖ ≤ D*probeLog N*Real.sqrt (probeH N)*bulkRho N γ t)
    (e : LocalEdge P) :
    Individual.signal B e P.t₁ ≤ price B β D * Real.log N *
      ((N:ℝ)^(-(1/2:ℝ)+γ)*Real.exp (B.T/probeH N) + adjacentRoot e B.T Tbar A₀) := by
  have one : 1 < N := by omega
  have pos : 0 < N := by omega
  have n3 : (3:ℝ) ≤ N := by exact_mod_cast hn
  have lp : 1 ≤ probeLog N := (one_lt_log_of_three_le n3).le
  have logp := zero_lt_one.trans_le lp
  have h : Real.sqrt (probeH N) ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    rw [probeH,Real.rpow_neg logp.le,inv_le_one₀ (Real.rpow_pos_of_pos logp _)]
    exact Real.one_le_rpow lp (by norm_num)
  have r (i A) (z : IsBulkAdmissible G (bulkK0 β) i A) (t : ℝ) (ht : t ∈ Icc 0 s) :
      ‖bulkRemainderIntegral B P i A t‖ ≤ D*probeLog N*bulkRho N γ B.T := by
    refine (remainder i A z t ht).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) h)
      (bulkRho_le_of_le one (ht.2.trans sys.2.1)) (bulkRho_nonneg pos) (by positivity)
  have m := Individual.both sys hn ap tp comp groups r e
    (fun _ h => below (T:=B.T) (Tbar:=Tbar) (A₀:=A₀) h)
  have eq : Real.log P.N = probeLog N := by rw [sys.2.2.2.2.1];rfl
  rw [eq] at m
  rw [root]
  have b := trace_fee au lp P.hN (nonnegative e B.T Tbar A₀)
  have c := bulkTraceConst_pos B β
  have y := bulkRho_nonneg (γ:=γ) (t:=B.T) pos
  refine m.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by positivity))).trans ?_)
  change _ ≤ price B β D * probeLog N * (bulkRho N γ B.T + _)
  unfold price
  let V := Real.sqrt (adjacentPeak e B.T Tbar A₀/P.N)
  have ex : 0 ≤ 2*D*probeLog N*V + 2*(bulkK0 β:ℝ)*bulkTraceConst B β*probeLog N*bulkRho N γ B.T :=
    by unfold V; positivity
  unfold V at ex
  linarith only [ex]

end
end CoulombR12.IndividualDetails
