import CoulombR12.Dates.Requests

/-! At most b+gk+g coordinates can move arbitrarily. Every other changed stamp moves by at most one bin. -/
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
    {Tbar A₀ C ℓ R Q w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

open Sync
variable {J : Pins.Request n} {j : Sym2 (Fin n)} {b₀ : ℕ}
    (s : Ready cal u r.p Λ d M P) (z : Changes cal u r.p d P.N)
    (req : Valid B u r f H b₀ J)
    (chosen : H ∈ Pins.underlying (pool r B u ε D Z P.t₁ hn f I s₀))

structure Slots (r : Coordinates.Range) (Λ : Finset ℝ) (d : ℝ) : Prop where
  support : ∀ v ∈ Λ, 0 < v
  all : ∀ i ≤ r.g, Scales.levels r i ∈ Λ
  sizes : Pins.Slots r.g (Scales.levels r) d

variable (v : Slots r Λ d)

include s req v in
theorem paid (m : j ∈ H.edgeSet) (k : ℕ) :
    (draws B u r f M J j).real univ ≤
      40 * (draws B u r f M J j).real (choices B u r f H k d M J j) := by
  simp only [draws,Function.comp_apply]
  unfold choices
  split
  next tag =>
    split
    next pair => exact zero_pay pair M
    next out =>
      have sep := s.apart v.support (v.all _ req.index) req.gap m tag out
      exact separate_pay s sep (v.sizes.d_lt (req.index.trans (Nat.le_succ _))).le out
  next off =>
    rw [fresh,ite_eq_right off]
    exact ordinary_pay s.toSchedule off _ fun pr => (req.targets j m pr).2.2

def special (B : VlasovBackground) (u : Settings) (f : Sym2 (Fin n) → LocalEdge P)
    (H : Full n) (k : ℕ) (J : Pins.Request n) :=
  J.prescribed ∪ Pins.loopSupport H k ∪
    (Set.toFinite (H.edgeSet ∩ (flags B u.ψ f : Set (Sym2 (Fin n))))).toFinset

include chosen req in
theorem special_card (k : ℕ) : (special B u f H k J).card ≤ Pins.shifts r.g k b₀ := by
  have a := few chosen
  rw [Set.ncard_eq_toFinset_card] at a
  obtain ⟨X,v,rfl⟩ := (Pins.underlying_iff _ _).mp chosen
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
    (Nat.add_le_add req.size (Pins.loopSupport_bound X v.2.1 k))) a.le)

include s z in
theorem short_move (m : j ∈ H.edgeSet) (move : changed B u r f H k J j)
    (avoid : j ∉ special B u f H k J)
    {x y : ℝ} (old : x ∉ exceptions B u r.p d (f j)) (new : y ∈ choices B u r f H k d M J j) :
    |y-x| < blockLen B.T n := by
  simp only [special,Finset.mem_union,not_or] at avoid
  have off : ¬marked B u.ψ (f j) := fun tag => avoid.2 ((Set.Finite.mem_toFinset _).mpr
    ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using H.edgeSet_subset m,tag⟩⟩)
  have no : ¬governed B u r.p f H k J j := fun q => avoid.1.2 q.2.1
  have force := ((move.resolve_left off).resolve_left avoid.1.1).resolve_left no
  rw [choices,ite_eq_right off] at new
  rw [exceptions,ite_eq_right off] at old
  rw [← s.size]
  exact narrow s z off force.1.1 (force.2.resolve_left avoid.1.1) old new.2

include s z chosen req v in
theorem replace (k : ℕ) :
    Replacement H (Extraction.times B u f P.t₁) (draws B u r f M J)
      B.T n (Pins.shifts r.g k b₀) (exceptions B u r.p d ∘ f) (choices B u r f H k d M J) := by
  let D := (Set.toFinite H.edgeSet).toFinset.filter (changed B u r f H k J)
  have mem (j) : j ∈ D ↔ j ∈ H.edgeSet ∧ changed B u r f H k J j := by simp [D]
  refine ⟨fun j _ => fresh_total s.toSchedule (f j) r J.slot,fun _ _ => choices_sub s.stop,
    D,special B u f H k J,fun j m => ((mem j).mp m).1,special_card req chosen k,
    fun j m fix => stable (fun a => fix ((mem j).mpr ⟨m,a⟩)),
    fun j m => paid s req v ((mem j).mp m).1 k,?_⟩
  exact fun j m a _ b _ c => short_move s z ((mem j).mp m).1 ((mem j).mp m).2 a b c

end
end CoulombR12.Dates
