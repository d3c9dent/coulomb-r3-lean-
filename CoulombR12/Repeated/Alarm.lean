import CoulombR12.VelocityCost.Theorem
import CoulombR3.Section3.SpeedRetry

/-! Physical lower bounds for the repeated edge and its heavy neighbour. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Repeated
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

def Alarm (_F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (e f : LocalEdge B) :=
  e.Adj f ∧ B.N^(1-3*w.p.sigma) ≤ Wt f T A.Tbar A.A univ B.t₁ ∧
    B.N^(-w.p.a/2) ≤ Dt e A.Tbar univ B.t₁ ∧
    B.N^(-(1/1000:ℝ)) ≤ Rt e T A.Tbar A.A B.t₁

include tr
lemma d_total (lg : logOK p A.A B.N) (pay : B.N^(-p.a/2) ≤ Dt e A.Tbar univ B.t₁) :
    B.N^(-p.a) ≤ Marks.weight e T A.Tbar A.A := by
  rw [Dend _ _ tr.pos.le] at pay
  have m := pay.trans (Sync.dstar_le e tr.setup.h0 (F.ha.trans_le F.haT) A.tp A.ap
    tr.setup.n₃ tr.first.mem.2)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos B.hN (p.a/2))
  rw [←Real.rpow_add B.hN,show p.a/2 + -p.a= -p.a/2 by ring]
  exact m.trans (mul_le_mul_of_nonneg_right lg measureReal_nonneg)

variable (alarm : Alarm F w A e f)
include alarm

lemma high : B.N^(1-3*w.p.sigma) ≤ Marks.weight f T A.Tbar A.A :=
  alarm.2.1.trans (Binned.wt_le tr f univ)

theorem seed (k : ℕ) (lg : logOK w.p A.A n) :
    ∃ J : Full n, Reduction.Seed n (Graph.sums F.base A (labels hn hc) B.t₁) k J ∧
      name e ∈ J.edgeSet ∧ name f ∈ J.edgeSet ∧
      Reduction.loss n (Flight.adjusted F A (labels hn hc)) J ≤ w.p.a := by
  have nn : 1 ≤ B.N := by linarith [tr.setup.n₃]
  have one := (Real.one_le_rpow nn (show 0 ≤ 1-3*w.p.sigma by
    linarith [(VelocityTest.high_sigma w.p).1])).trans (high tr alarm)
  exact Binned.seed tr k alarm.1 w.p.a_pos.le (VelocityTest.a_small w.p).2
    (d_total tr (p:=w.p) (by rwa [tr.setup.size]) alarm.2.2.1)
    ((Real.rpow_le_one_of_one_le_of_nonpos nn (neg_nonpos.mpr w.p.a_pos.le)).trans one) (.inr one)

lemma unmarked (bd : Binned.Bound F w A B) (sm : 100*A.ψ ≤ 1/3) :
    ¬Marks.marked F.base A.ψ f := by
  have a : 1 < B.N := by linarith [tr.setup.n₃]
  have m := Real.rpow_lt_rpow_of_exponent_lt a
    (show 100*A.ψ < -(1/3:ℝ)+(1-3*w.p.sigma) by linarith [(VelocityTest.high_sigma w.p).1])
  rw [Real.rpow_add B.hN] at m
  have l : B.N^(-(1/3:ℝ)) ≤ f.initialScale :=
    (bd _ _ f.property.2.2 0 (left_mem_Icc.mpr tr.pos.le)).lower
  exact fun u => (m.trans_le (mul_le_mul l (high tr alarm)
    (Real.rpow_pos_of_pos B.hN _).le (tr.setup.toSetup.pos f).le)).not_ge
    (tr.past.tests.marked_bound u).1

end
end CoulombR12.Repeated
