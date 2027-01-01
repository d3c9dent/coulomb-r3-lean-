import CoulombR12.Dates.Payment

/-! Lemma l:goodtimes. Sum over unstamped graphs after an arbitrary time-independent choice of prescriptions and reduction for each graph. -/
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

open Sync
variable {J : Pins.Request n} {j : Sym2 (Fin n)} {b₀ : ℕ}
    (s : Ready cal u r.p Λ d M P) (z : Changes cal u r.p d P.N)
    (req : Valid B u r f H b₀ J)
    (chosen : H ∈ Pins.underlying (pool r B u ε D Z P.t₁ hn f I s₀))

variable (sl : Slots r Λ d)

def admitted (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k b₀ : ℕ) (d M Z : ℝ)
    (J : Pins.Request n) (hn : 3 ≤ n) :=
  accepted H B.T (by exact_mod_cast hn : 3 ≤ (n:ℝ)) Z (Pins.shifts r.g k b₀)
    (choices B u r f H k d M J)

def GoodTimes (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (hn : 3 ≤ n) (I : Full n) (a₀ s₀ : ℕ → ℝ)
    (d M ε D Z W : ℝ) :=
  let Y := pool r B u ε D Z P.t₁ hn f I s₀
  (∀ H ∈ Pins.underlying Y, selected r B u ε D Z P.t₁ hn f H ∧
    ∃ i ≤ r.g, Gap B u r f H i) ∧
  ∀ (k b₀ : ℕ) (R₀ : Full n → Pins.Request n),
    (∀ H ∈ Pins.underlying Y, Valid B u r f H b₀ (R₀ H)) →
    let E := fun H => admitted B u r f H k b₀ d M Z (R₀ H) hn
    (∀ H ∈ Pins.underlying Y, MeasurableSet (E H)) ∧
    W/2 ≤ ∑ H ∈ Pins.underlying Y,
      Pins.retainedCost (flags B u.ψ f) a₀ ((n:ℝ)^u.ζ) (sums B u f P.t₁) H *
      (Pins.timeProduct (draws B u r f M (R₀ H)) H).real (E H)

variable (st : Stage B u r D Z P.t₁ hn f)
include s z sl st in
theorem goodtimes {W : ℝ}
    (pay : Pay r B u ε D Z P.t₁ hn f I a₀ s₀ (exceptions B u r.p d ∘ f) W) :
    GoodTimes B u r f hn I a₀ s₀ d M ε D Z W := by
  refine ⟨fun H m => ⟨certified st m,Extraction.gap m sl.sizes s.jump.one⟩,?_⟩
  intro k b₀ R₀ ok E
  refine ⟨fun H m => accepted_meas H B.hT _ _ _ (fun j t => choices_meas s.setup (ok H m) t),?_⟩
  let _ : ∀ H j, IsFiniteMeasure (draws B u r f M (R₀ H) j) :=
    fun H j => fresh_finite s.setup B u r (R₀ H).slot M (f j)
  exact pay (Pins.shifts r.g k b₀) (fun H => draws B u r f M (R₀ H))
    (fun H => choices B u r f H k d M (R₀ H))
    (fun H m => replace s z (ok H m) m sl k)

end
end CoulombR12.Dates
