import CoulombR12.Dates.Exclusions

/-! Pass the physical exclusion probability to the actual distribution used for graph selection. The correction multiplier cancels on every unmarked edge. -/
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

structure Schedule (cal : Calibration B) (u : Settings) (p : LocalTestParams) (d M : ℝ)
    (P : GroupSystem n) : Prop where
  setup : Graph.Setup P
  size : P.N = n
  stop : P.t₁ ≤ B.T
  date : 0 < P.t₁
  dp : 0 < d
  paid : Fees cal M d P.N
  shift : ∀ ν ≥ d, 2 * P.N^d * P.N^(-(2*ν)) < blockLen B.T P.N
  point : ∀ e : LocalEdge P, (physical B u e).real (failure B u d e) ≤ P.N^(-d)*mass B u e/4
  cert : ∀ e : LocalEdge P, Isolated B e u.ε → cal.Applies e
  primary : ∀ e : LocalEdge P, ¬marked B u.ψ e → centred B u e → Peak cal d e
  marks : ∀ e : LocalEdge P, marked B u.ψ e → Isolated B e u.ε
  close : ∀ e : LocalEdge P, recent B u p e → Nearby B u d e
  actual : Angles.Local B P u.ε u.Tbar u.A p

variable (s : Schedule cal u p d M P)

namespace Schedule
include s

theorem loss (off : ¬marked B u.ψ e) :
    (physical B u e).real (excluded B u p d e) ≤ P.N^(-d)*mass B u e :=
  rare s.setup (s.point e) (fun x => (Peak.tails s.setup s.paid (s.primary e off x) u).1)
    (s.close e)

theorem restricted (off : ¬marked B u.ψ e) (V : Set ℝ) :
    (law B u e P.t₁).real V = ratio B u e P.t₁ * (physical B u e).real V := by
  rw [s.setup.plain off ⟨s.date.le,le_rfl⟩]
  change _ * PrefixMass.Wt e B.T u.Tbar u.A V P.t₁ = _
  rw [PrefixMass.Wend e B.T u.Tbar u.A s.date.le V]

theorem rare_law (e : LocalEdge P) :
    (law B u e P.t₁).real (exceptions B u p d e) ≤
      (n:ℝ)^(-d)*(law B u e P.t₁).real univ := by
  unfold exceptions
  split
  next tag =>
    rw [s.setup.tagged tag,compl_inter_self,measureReal_empty,mul_zero]
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg
  next off =>
    rw [s.restricted off,s.restricted off,←s.size,mul_left_comm (P.N^(-d))]
    exact mul_le_mul_of_nonneg_left (s.loss off)
      (zero_le_one.trans (s.setup.ratio_lb B u e ⟨s.date.le,le_rfl⟩))

theorem admissible (f : Sym2 (Fin n) → LocalEdge P) :
    Exclusions B u P.t₁ d f (exceptions B u p d ∘ f) := by
  refine ⟨?_,fun j => exceptions_meas s.setup B u p d (f j),fun j _ => s.rare_law (f j)⟩
  intro j _ t ht
  change t ∉ exceptions B u p d (f j) at ht
  unfold exceptions at ht
  split at ht
  · exact (not_not.mp ht).2
  exact (good ht).1.2.trans s.stop

end Schedule

end
end CoulombR12.Dates
