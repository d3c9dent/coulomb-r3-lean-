import CoulombR12.IntervalTail.Isolated

/-! The same charge envelope works for both the original and the reinserted time. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalTail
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
open IntervalEvent (slice Hit Duo installment)
open Passages.Angles (primary impact)
variable {r₁ : ℝ} {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B) (hit : Hit F A p s₁ s₂ e)


variable (cost : Costs cal A p B.N) (big : ¬Moments.Minor w A f)
    (off : ¬Marks.marked F.base A.ψ f) (adj : e.Adj f) (read : Dates.Reading F.base A w f J d M t)
    (u : d ≤ p.nu) (sp : p.a = w.p.a)

include tr reg hit cost big off adj read u sp in
theorem retained (loc : |s-centre e| ≤ span n p) :
    (f.dStar A.Tbar).real (slice s₁ s₂) ≤ factor A n p s t * Marks.weight f T A.Tbar A.A := by
  unfold factor
  by_cases y : |t-s| ≤ 6*span n p
  · rw [ite_eq_left y]
    exact (IntervalEvent.D_total tr f _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by unfold span; positivity))
        measureReal_nonneg)
  rw [ite_eq_right y,zero_add,←reg.size]
  have h := far hit loc y
  rw [←reg.size] at h
  rcases Classical.em (Isolated F.base f A.ε) with iso|no
  · exact isolated tr reg hit cost big off adj read u sp iso h
  exact unseparated tr reg cost big read sp no h

def bill (A : Graph.Settings) (n : ℕ) (p : LocalTestParams) (s t : ℝ) :=
  2*(n:ℝ)^(10*p.chi)*factor A n p s t

lemma bill_nn (A : Graph.Settings) (nn : 1 ≤ (n:ℝ)) (p : LocalTestParams) (s t : ℝ) :
    0 ≤ bill A n p s t := by
  unfold bill factor span
  split <;> positivity [A.ap,Real.log_nonneg nn]

include hit in
lemma replacement (loc : |s-centre e| ≤ span n p) (a : t ∈ slice s₁ s₂) :
    Relocate.rate A p n ≤ bill A n p s t := by
  have y : |t-centre e| ≤ 2*span n p := hit.near _ a.1
  have nn : 0 ≤ span n p := by unfold span;positivity
  have u : |t-s| ≤ 6*span n p := by
    rw [abs_le] at y loc ⊢
    constructor <;> linarith
  rw [bill,factor,ite_eq_left u]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right nn) (by positivity)

include tr reg hit cost big off adj read u sp in
theorem unchanged (loc : |s-centre e| ≤ span n p) :
    installment A p s₁ s₂ f ≤ bill A n p s t * Marks.weight f T A.Tbar A.A := by
  rw [bill,mul_assoc (2*(n:ℝ)^(10*p.chi))]
  exact mul_le_mul_of_nonneg_left (retained tr reg hit cost big off adj read u sp loc)
    (by positivity)

end
end CoulombR12.IntervalTail
