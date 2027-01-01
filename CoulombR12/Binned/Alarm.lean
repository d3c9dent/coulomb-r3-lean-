import CoulombR12.Binned.Bin
import CoulombR12.Binned.Range
import CoulombR3.Section3.SpeedLocal

/-! Velocity alarms for the W, D and P tests on an arbitrary stopped interval. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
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

open VelocityTest (logOK Row)
include tr in
lemma d_bin {j : ℕ} (lg : logOK p A.A B.N) (low : LocalEdge.dyadicScale j ≤ B.N^(-p.sigma))
    (pay : B.N^(-p.a) ≤ Dt e A.Tbar (e.scaleWindow j) B.t₁) :
    B.N^(p.sigma/2) ≤ Marks.weight e T A.Tbar A.A := by
  rw [Dend _ _ tr.pos.le] at pay
  have np := B.hN
  have nn : 0 ≤ Marks.weight e T A.Tbar A.A := measureReal_nonneg
  have q : 0 ≤ LocalEdge.dyadicScale j := by unfold LocalEdge.dyadicScale; positivity
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np (p.a/2-p.sigma))
  refine le_trans ?_ ((pay.trans (bin_le tr _ _)).trans ?_)
  · rw [← Real.rpow_add np]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [tr.setup.n₃]) ?_
    unfold LocalTestParams.a LocalTestParams.rho; linarith [p.sigma_pos]
  rw [sub_eq_add_neg,Real.rpow_add np]
  exact mul_le_mul_of_nonneg_right (mul_le_mul lg low q (by positivity)) nn


def shell (_F : FlowData a T) (A : Graph.Settings) (p : LocalTestParams) (e f : LocalEdge B) :=
  ∃ j ∈ Stop.shells n, (B.N^p.lam ≤ Wt e T A.Tbar A.A (e.scaleWindow j) B.t₁ ∨
    (LocalEdge.dyadicScale j ≤ B.N^(-p.sigma) ∧ B.N^(-p.a) ≤ Dt e A.Tbar (e.scaleWindow j) B.t₁)) ∧
    B.N^(1-p.rho) * LocalEdge.dyadicScale j^2 ≤ Wt f T A.Tbar A.A univ B.t₁

def pointTest (_F : FlowData a T) (A : Graph.Settings) (p : LocalTestParams) (e f : LocalEdge B) :=
  B.N^(1-p.rhoStar) * e.initialScale^2 ≤ Wt e T A.Tbar A.A univ B.t₁ ∧
    B.N^p.lamStar ≤ Wt f T A.Tbar A.A univ B.t₁

def Pair (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings) (e f : LocalEdge B) (ρ h : ℝ) :=
  e.Adj f ∧ ∃ Q, Near w F e Q ∧
    ((B.N^h ≤ Marks.weight e T A.Tbar A.A ∧ B.N^(1-ρ)*Q^2 ≤ Marks.weight f T A.Tbar A.A) ∨
     (B.N^(1-ρ)*Q^2 ≤ Marks.weight e T A.Tbar A.A ∧ B.N^h ≤ Marks.weight f T A.Tbar A.A))

include tr in
lemma from_shell (bd : Bound F w A B) (lg : logOK w.p A.A n) (adj : e.Adj f)
    (m : shell F A w.p e f ∨ pointTest F A w.p e f) :
    Pair F w A e f w.p.rho (w.p.sigma/2) ∨ Pair F w A e f w.p.rhoStar w.p.lamStar := by
  rcases m with ⟨j,_,v,u₁⟩|⟨v,u₁⟩
  · left
    refine ⟨adj,LocalEdge.dyadicScale j,?_,.inl ⟨?_,u₁.trans (wt_le tr f _)⟩⟩
    · have h : (e.scaleWindow j).Nonempty := by
        by_contra! h
        rcases v with v|⟨_,v⟩
        · rw [Wend _ _ _ _ tr.pos.le,h,measureReal_empty] at v
          exact (Real.rpow_pos_of_pos B.hN _).not_ge v
        rw [Dend _ _ tr.pos.le,h,measureReal_empty] at v
        exact (Real.rpow_pos_of_pos B.hN _).not_ge v
      obtain ⟨t,u⟩ := h
      exact near bd ⟨le_min tr.pos.le (le_max_right ..),min_le_left ..⟩ u.2
    rcases v with v|⟨t,z⟩
    · refine (Real.rpow_le_rpow_of_exponent_le (by linarith [tr.setup.n₃] : 1 ≤ B.N) ?_).trans (v.trans (wt_le tr _ _))
      unfold LocalTestParams.sigma;linarith [w.p.hlam_pos]
    exact d_bin tr (p:=w.p) (by rw [tr.setup.size];exact lg) t z
  exact .inr ⟨adj,e.initialScale,near bd ⟨le_rfl,tr.pos.le⟩ le_rfl,
    .inr ⟨v.trans (wt_le tr _ _),u₁.trans (wt_le tr _ _)⟩⟩


end
end CoulombR12.Binned
