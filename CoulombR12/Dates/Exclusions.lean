import CoulombR12.Dates.Recent

/-! Budget for the three possible failures under a physical law. Marked graph draws have no exclusion on their support. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

open Angles Individual Extraction
variable {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {Tbar A₀ C ℓ R Q v w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

def centred (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  Isolated B e u.ε ∧ P.N^(-u.ψ/100) ≤ primary e ∧
    P.N^(-(1/10:ℝ)) ≤ Graph.total B u e P.t₁

def excluded (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (d : ℝ) (e : LocalEdge P) :=
  (domain u e)ᶜ ∪ failure B u d e ∪
    (if centred B u e then (band e (P.N^d))ᶜ else ∅) ∪
    (if recent B u p e then (neighbourhood B u e)ᶜ else ∅)

def exceptions (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (d : ℝ)
    (e : LocalEdge P) := if marked B u.ψ e then (Icc 0 B.T)ᶜ else excluded B u p d e

theorem band_meas (e : LocalEdge P) (M : ℝ) : MeasurableSet (band e M) :=
  measurableSet_le (continuous_id.sub continuous_const).abs.measurable measurable_const

include h in
theorem excluded_meas (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (d : ℝ) (e : LocalEdge P) : MeasurableSet (excluded B u p d e) := by
  apply MeasurableSet.union
  · refine (measurableSet_Icc.compl.union (failure_meas h B u d e)).union ?_
    split
    · exact (band_meas ..).compl
    exact MeasurableSet.empty
  split
  · exact measurableSet_Icc.compl
  exact MeasurableSet.empty

include h in
theorem exceptions_meas (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (d : ℝ) (e : LocalEdge P) : MeasurableSet (exceptions B u p d e) := by
  unfold exceptions
  split
  · exact measurableSet_Icc.compl
  exact excluded_meas h B u p d e

theorem good (z : t ∉ excluded B u p d e) :
    t ∈ domain u e ∧ Pins.scaleAt e t ≤ Pins.scaleBudget P.N d (mass B u e) ∧
    (centred B u e → t ∈ band e (P.N^d)) ∧
    (recent B u p e → t ∈ neighbourhood B u e) := by
  unfold excluded at z
  simp only [mem_union,not_or,mem_compl_iff,not_not,failure,mem_ofPred_eq,not_lt] at z
  refine ⟨z.1.1.1,z.1.1.2,fun a => ?_,fun a => ?_⟩
  · simpa only [ite_eq_left a,mem_compl_iff,not_not] using z.1.2
  simpa only [ite_eq_left a,mem_compl_iff,not_not] using z.2

include h in
theorem rare (point : (physical B u e).real (failure B u d e) ≤ P.N^(-d)*mass B u e/4)
    (far : centred B u e → (physical B u e).real (band e (P.N^d))ᶜ ≤ P.N^(-d)*mass B u e/4)
    (late : recent B u p e → Nearby B u d e) :
    (physical B u e).real (excluded B u p d e) ≤ P.N^(-d)*mass B u e := by
  let _ := (h.omega B u e).finite
  have nn := mul_nonneg (Real.rpow_nonneg P.hN.le (-d)) (show 0 ≤ mass B u e from measureReal_nonneg)
  have add {S : Set ℝ} {R : Prop} (a : R → (physical B u e).real S ≤ P.N^(-d)*mass B u e/4) :
      (physical B u e).real (if R then S else ∅) ≤ P.N^(-d)*mass B u e/4 := by
    split
    · exact a ‹R›
    rw [measureReal_empty]
    positivity
  unfold excluded
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (domain_full h B u e).le point))
      (add far))) (add (fun a => (late a).rare))).trans ?_)
  linarith

end
end CoulombR12.Dates
