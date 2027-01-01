import CoulombR12.RoughError.Admissible

/-! Two logarithms suffice for all retained-force histories of logarithmic depth and bounded total duration, uniformly over the pin errors. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.RoughError
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 Primitive Returns
open scoped Interval
open Asymptotics
variable {N D G : ℝ}
set_option synthInstance.maxSize 8192

open Probe Exceptional SimpleGraph
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n : ℕ} {a T R C L s t K : ℝ} {F : FlowData a T}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {B : GroupSystem n} {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ} {w₀ : Targets}
  {l : Primitive.Level} {M : ℝ}

def coeff (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M K L : ℝ) :=
  let P := Real.exp ((1+F.C)*(M+2))
  let m := (2:ℝ)+2*bulkK0 r₁.β
  4*P*(2*(K+1)*m+K*(4*L))*prefactor F r₁ u₀

def bound (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M K L N : ℝ) :=
  coeff F r₁ u₀ M K L * (Real.log N)^2 * principal N

lemma coeff_pos (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M : ℝ)
    (kp : 0 ≤ K) (lp : 0 ≤ L) : 0 < coeff F r₁ u₀ M K L := by
  have := zero_lt_one.trans_le (one F r₁ u₀)
  unfold coeff
  positivity

theorem fine (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M : ℝ)
    (kp : 0 ≤ K) (hn : 3 ≤ n)
    (e : price l n = prefactor F r₁ u₀ * Real.log n * principal n) :
    Fine l F r₁ M K L n (bound F r₁ u₀ M K L n) := by
  let P := Real.exp ((1+F.C)*(M+2))
  let m : ℝ := 2+2*bulkK0 r₁.β
  have mp : 0 ≤ m := by unfold m; positivity
  have pp : 0 < P := Real.exp_pos _
  intro R D rn rg dn dg
  have y := (one_lt_log_of_three_le (show 3 ≤ (n:ℝ) by exact_mod_cast hn)).le
  have yn := zero_le_one.trans y
  have pn := price_nn (n:=n) l
  change 4*(P*(2*(R+1)*(m*price l n)+R*(4*D))) ≤ _
  calc
    _ ≤ 4*(P*(2*(K*Real.log n+Real.log n)*(m*price l n)+
        K*Real.log n*(4*(L*price l n)))) := by gcongr
    _ = _ := by rw [e,bound,coeff];dsimp [m,P];ring

theorem negligible (F : FlowData a T) (r₁ : Coordinates.Range) (u₀ : Graph.Settings) (M K L : ℝ) :
    (fun n : ℕ => bound F r₁ u₀ M K L n) =o[atTop] (fun n => Route.coarse n) := by
  have h := (little 2).const_mul_left (coeff F r₁ u₀ M K L)
  apply Asymptotics.IsBigO.trans_isLittleO _ h
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have lp := Real.log_nonneg np
  have pp : 0 ≤ principal n := by unfold principal;positivity
  have cp : 0 ≤ rhs n := by unfold rhs;positivity
  simp only [bound,Real.rpow_two,one_mul,norm_mul,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg pp,Real.norm_of_nonneg cp]
  rw [mul_assoc]
  gcongr
  · exact le_add_of_nonneg_left zero_le_one
  · exact le_add_of_nonneg_right (by positivity)

end
end CoulombR12.RoughError
