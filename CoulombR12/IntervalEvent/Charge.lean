import CoulombR12.IntervalEvent.Hit

/-! Sum the actual interval charges after discarding neighbours of mass below n to the power minus six fifths. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalEvent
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
open Passages.Angles (centre duration)
variable {s₁ s₂ : ℝ} {l : ℕ}
open Passages.Individual (Isolated)
open WindowTest (discard discards neighbors_size)
include tr in
lemma D_total (f : LocalEdge B) (E : Set ℝ) :
    (f.dStar A.Tbar).real E ≤ A.A*Real.log (n:ℝ)*Marks.weight f T A.Tbar A.A := by
  rw [←tr.setup.size]
  let : IsFiniteMeasure (f.dStar A.Tbar) := ⟨lt_top_iff_ne_top.mpr (f.dStar_finite tr.setup.h0)⟩
  exact (measureReal_mono (μ:=f.dStar A.Tbar) (subset_univ E)).trans
    (Sync.dstar_le f tr.setup.h0 (F.ha.trans_le F.haT) A.tp A.ap tr.setup.n₃ tr.first.mem.2)

def usable (_F : FlowData a T) (A : Graph.Settings) (e : LocalEdge B) :=
  e.neighbors.filter fun f => (n:ℝ)^(-(6/5):ℝ) ≤ Marks.weight f T A.Tbar A.A

variable (hit : Hit F A p s₁ s₂ e)
include tr hit in
lemma charged (ok' : discard p A.A n) :
    1 ≤ ∑ f ∈ usable F A e, installment A p s₁ s₂ f := by
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let val₀ := fun f : LocalEdge B => (f.dStar A.Tbar).real (slice s₁ s₂)
  let b' := A.A*Real.log (n:ℝ)*(n:ℝ)^(-(6/5):ℝ)
  have bp : 0 ≤ b' := mul_nonneg (mul_nonneg A.ap.le (Real.log_nonneg nn)) (by positivity)
  have z : ∑ f ∈ e.neighbors, val₀ f ≤ ∑ f ∈ usable F A e, val₀ f + (n:ℝ)^(-10*p.chi)/2 := by
    rw [usable,Finset.sum_filter]
    refine le_trans (b:=∑ f ∈ e.neighbors,
      ((if (n:ℝ)^(-(6/5):ℝ) ≤ Marks.weight f T A.Tbar A.A then val₀ f else 0) + b')) ?_ ?_
    · refine Finset.sum_le_sum fun f _ => ?_
      split_ifs with h
      · exact le_add_of_nonneg_right bp
      rw [zero_add]
      exact (D_total tr _ _).trans (mul_le_mul_of_nonneg_left (le_of_not_ge h)
        (mul_nonneg A.ap.le (Real.log_nonneg nn)))
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (show (e.neighbors.card:ℝ) ≤ 4*n by
      exact_mod_cast neighbors_size e) bp).trans ok')
  have lb : (n:ℝ)^(-10*p.chi)/2 ≤ ∑ f ∈ usable F A e, val₀ f := by
    linarith [hit.paid.trans z]
  unfold installment
  rw [←Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lb (show 0 ≤ 2*(n:ℝ)^(10*p.chi) by positivity))
  rw [show -10*p.chi = -(10*p.chi) by ring,Real.rpow_neg (Nat.cast_nonneg _)]
  have pl := zero_lt_one.trans_le nn
  field_simp
  exact le_rfl


end
end CoulombR12.IntervalEvent
