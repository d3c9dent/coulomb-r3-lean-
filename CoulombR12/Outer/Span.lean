import CoulombR12.Outer.Omitted

/-! R12 l:span for unmarked cycles. Both ordered quantile intervals carry exactly one tenth of the physical mass. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)
variable {C A' : Finset (Sym2 (Fin n))} {j₁ i₁ : Sym2 (Fin n)}
    {S : Set (Sym2 (Fin n))} {Δ : ℝ} {U V' : Set ℝ}

def delta (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (C : Finset (Sym2 (Fin n))) (hC : C.Nonempty) := cycleSpan (clock B u ∘ f) C hC

structure Span (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (C : Finset (Sym2 (Fin n))) (Δ : ℝ)
    (j i : Sym2 (Fin n)) (U V : Set ℝ) : Prop where
  ext : j ∈ C
  mid : i ∈ C
  ne : j ≠ i
  outer : (U = Dates.core B u (f j) (1/10) (1/5) ∨ U = Dates.core B u (f j) (4/5) (9/10))
  central : (V = Dates.core B u (f i) (1/2) (3/5) ∨ V = Dates.core B u (f i) (2/5) (1/2))
  sep : ∀ x ∈ U, ∀ y ∈ V, Δ/3 ≤ |x-y|

include w in
theorem choose (off : ∀ j ∈ C, ¬marked B u.ψ (f j)) (cnt : 3 ≤ C.card)
    (hC : C.Nonempty) :
    ∃ j i U V, Span B u f C (delta B u f C hC) j i U V := by
  let funQ := clock B u ∘ f
  obtain ⟨j,m,i,t,ne,v⟩ := lemma_2_10_span_edges funQ (fun _ => clock_mono w _) C cnt
  have eq (j) (hj : j ∈ C) (x y) :
      quantileInterval funQ j x y = Dates.core B u (f j) x y := by
    simp only [quantileInterval,Dates.core,funQ,Function.comp_apply,clock,ite_eq_right (off j hj)]
  rcases v with v|v
  · refine ⟨j,i,_,_,m,t,ne,.inl (eq j m _ _),.inl (eq i t _ _),?_⟩
    intro x hx y hy
    exact (v x hx y hy).trans ((le_abs_self _).trans_eq (abs_sub_comm y x))
  refine ⟨j,i,_,_,m,t,ne,.inr (eq j m _ _),.inr (eq i t _ _),?_⟩
  intro x hx y hy
  exact (v x hx y hy).trans (le_abs_self _)

namespace Span
variable (a₀ : Span B u f C Δ j₁ i₁ U V')
include a₀

lemma intervals (h : Graph.Setup P) :
    U ⊆ decile B u (f j₁) ∧ V' ⊆ Dates.middle B u (f i₁) ∧
    MeasurableSet U ∧ MeasurableSet V' := by
  constructor
  · rcases a₀.outer with eq|eq <;> rw [eq] <;>
      exact nest h _ _ _ (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · rcases a₀.central with eq|eq <;> rw [eq] <;>
      exact nest h _ _ _ (by norm_num) (by norm_num)
  · rcases a₀.outer with eq|eq <;> rw [eq] <;> exact measurableSet_Icc
  rcases a₀.central with eq|eq <;> rw [eq] <;> exact measurableSet_Icc

lemma probabilities (h : Graph.Setup P) :
    (physical B u (f j₁)).real U = Dates.mass B u (f j₁)/10 ∧
    (physical B u (f i₁)).real V' = Dates.mass B u (f i₁)/10 := by
  constructor
  · rcases a₀.outer with eq|eq <;>
      rw [eq,interval_mass h _ _ _ (by norm_num) (by norm_num) (by norm_num)] <;> ring
  rcases a₀.central with eq|eq <;>
    rw [eq,interval_mass h _ _ _ (by norm_num) (by norm_num) (by norm_num)] <;> ring

end Span


end
end CoulombR12.Outer
