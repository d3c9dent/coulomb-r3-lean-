import CoulombR12.Outer.Span

/-! The edge assigned the outer interval and all central choices are made before drawing any times. -/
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

def issue (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (l : ℕ) (A' : Finset (Sym2 (Fin n))) (j₁ i₁ : Sym2 (Fin n)) (U V : Set ℝ)
    (S : Set (Sym2 (Fin n))) : Pins.Request n :=
  ⟨l,A',fun j => if j = j₁ then U else if j = i₁ then V else Dates.middle B u (f j),S⟩

namespace Span
variable (plan : Span B u f C Δ j₁ i₁ U V')
    (off : ∀ j ∈ A', ¬marked B u.ψ (f j))
    (sub : C ⊆ A') (part : ∀ j ∈ A', j ∈ H.edgeSet)
    (gap : Gap B u r f H l)

include w plan off gap in
theorem valid (size : A'.card ≤ b₀) :
    Valid B u r f H b₀ (issue B u f l A' j₁ i₁ U V' S) := by
  refine ⟨w.index,gap,size,?_⟩
  intro j _ m
  have h := w.data.setup
  have pos : 0 < Dates.mass B u (f j) := (h.omega B u _).pos
  refine ⟨off _ m,?_⟩
  simp only [issue]
  split
  next x =>
    subst j
    exact ⟨(plan.intervals h).2.2.1,by rw [(plan.probabilities h).1]; linarith⟩
  split
  next x =>
    subst j
    exact ⟨(plan.intervals h).2.2.2,by rw [(plan.probabilities h).2]; linarith⟩
  exact ⟨measurableSet_Icc,by linarith [middle_mass h B u (f j)]⟩

include plan in
theorem remaining (h : Graph.Setup P) {j : Sym2 (Fin n)} (ne : j ≠ j₁) :
    (issue B u f l A' j₁ i₁ U V' S).target j ⊆ Dates.middle B u (f j) := by
  simp only [issue,ite_eq_right ne]
  split
  next x =>
    subst j
    exact (plan.intervals h).2.1
  exact Subset.rfl

variable (req : Valid B u r f H b₀ (issue B u f l A' j₁ i₁ U V' S))
    (atTime : τ ∈ admitted B u r f H k b₀ d M Z (issue B u f l A' j₁ i₁ U V' S) hn)

include plan sub part req atTime in
theorem gap_time : Δ/3 ≤ |τ j₁-τ i₁| := by
  have x := target_time req atTime (part _ (sub plan.ext)) (sub plan.ext)
  have y := target_time req atTime (part _ (sub plan.mid)) (sub plan.mid)
  simp only [issue,ite_true,ite_eq_right plan.ne.symm] at x y
  exact plan.sep _ x _ y

include plan part req atTime in
theorem control (h : Graph.Setup P) (j) (m : j ∈ A') :
    τ j ∈ decile B u (f j) ∧ (j ≠ j₁ → τ j ∈ Dates.middle B u (f j)) := by
  have x := target_time req atTime (part _ m) m
  by_cases b : j = j₁
  · subst j
    simp only [issue,ite_true] at x
    exact ⟨(plan.intervals h).1 x,fun a => (a rfl).elim⟩
  have v := plan.remaining h b x
  exact ⟨nest h _ _ _ (by norm_num : (1/10:ℝ) ≤ 1/4) (by norm_num : (3/4:ℝ) ≤ 9/10) v,fun _ => v⟩

end Span


end
end CoulombR12.Outer
