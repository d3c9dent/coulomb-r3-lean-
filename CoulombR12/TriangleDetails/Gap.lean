import CoulombR12.TriangleDetails.Paid
import CoulombR12.FineGate.Lag

/-! Snapshot and lag for a clustered triangle. Both the pin and the additional encounter are evaluated on the same prefix, with the uniform speed bound at both true endpoints. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TriangleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Orbit
open Returns Probe Exceptional
open CoulombR3.Section2.Background
open LaunchPrice (cut scale)
open Initial (ud ud_pos)
open LaunchTest (fine tolerance)
open scoped RealInnerProductSpace
attribute [local irreducible] Density.move
variable {n : ℕ} {a T C N L r p q R Q D c d s t : ℝ} {F : FlowData a T} {W : Weights}
    {S : Threshold W (Initial.law F.extended)}
    {X Y : ℝ → PhasePoint} {Z : ℝ → R3} {P : GroupSystem n} {i j k : Fin n}

open Excisions (gap radius)

def lag (N : ℝ) := N^(-(1/3:ℝ))*gap N

lemma lag_eq (np : 0 < N) : lag N = N^(-(1/3:ℝ)-1/100) := by
  rw [lag,gap,←Real.rpow_add np,sub_eq_add_neg]

lemma small (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * radius n ≤ lag n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    Fan.absorb C (by norm_num : -(48/100:ℝ) < -(1/3:ℝ)-1/100)] with n k b
  rw [lag_eq (by exact_mod_cast k)]
  exact b

theorem triangle (a : FineGate.Fit P T D) (hs : s ∈ Icc 0 P.t₁) (ht : t ∈ Icc 0 P.t₁)
    (start : P.r i j s ≤ C * radius n) (finish : P.r i k t ≤ C * radius n) :
    P.r j k s ≤ 2*C*radius n + 2*D*|t-s| := by
  have x := (a.2 i s hs).2 t ht
  rw [abs_sub_comm] at x
  have y := (a.2 k t ht).2 s hs
  have v : dist (P.x j s) (P.x i s) ≤ C * radius n := by
    rw [dist_comm,dist_eq_norm]
    exact start
  have w : dist (P.x i t) (P.x k t) ≤ C * radius n := by
    rw [dist_eq_norm]
    exact finish
  rw [GroupSystem.r,←dist_eq_norm]
  refine (dist_triangle _ (P.x i s) _).trans ((add_le_add v
    ((dist_triangle _ (P.x i t) _).trans (add_le_add x
      ((dist_triangle _ (P.x k t) _).trans (add_le_add w y))))).trans_eq ?_)
  ring

theorem separated (C D L : ℝ) (lp : 0 ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {T Q s t : ℝ} {i j k : Fin n},
    FineGate.Fit P T D → s ∈ Icc 0 P.t₁ → t ∈ Icc 0 P.t₁ →
    (n:ℝ)^(-(1/3:ℝ)) ≤ L*Q → Q*gap n ≤ L*P.r j k s →
    P.r i j s ≤ C*radius n → P.r i k t ≤ C*radius n →
    Q*gap n ≤ L*P.r j k s ∧ P.r j k s ≤ 2*C*radius n + 2*D*|t-s| ∧
      lag n ≤ 4*L^2*D*|t-s| := by
  filter_upwards [small (4*L^2*C)] with n m P T Q s t i j k h hs ht q lo a b
  have u := triangle h hs ht a b
  have z : lag n ≤ L^2 * P.r j k s := by
    refine (mul_le_mul_of_nonneg_right q (show 0 ≤ gap n from
      Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans ?_
    rw [mul_assoc,sq,mul_assoc L L]
    exact mul_le_mul_of_nonneg_left lo lp
  exact ⟨lo,u,by linarith only [m,z,mul_le_mul_of_nonneg_left u (sq_nonneg L)]⟩

end
end CoulombR12.TriangleDetails
