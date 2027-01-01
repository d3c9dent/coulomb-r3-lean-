import CoulombR12.Dates.Ordinary
import CoulombR12.Dates.Marked

/-! Intervals and changes fixed on the unstamped graph. A prescribed set takes precedence, allowing the retained outer interval as well as ordinary interquartile requests. -/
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

def weak (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  (Isolated B e u.ε ∧ primary e < P.N^(-u.ψ/100)) ∨
  (¬Isolated B e u.ε ∧ (e.dStar u.Tbar).real univ ≤ P.N^(-p.a/2))

def governed (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ) (J : Pins.Request n)
    (j : Sym2 (Fin n)) :=
  j ∈ J.sync ∧ j ∈ Pins.loopSupport H k ∧ weak B u p (f j)

structure Valid (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (b₀ : ℕ) (J : Pins.Request n) : Prop where
  index : J.slot ≤ r.g
  gap : Gap B u r f H J.slot
  size : J.prescribed.card ≤ b₀
  targets : ∀ j ∈ H.edgeSet, j ∈ J.prescribed → ¬marked B u.ψ (f j) ∧
    MeasurableSet (J.target j) ∧ mass B u (f j) / 20 ≤ (physical B u (f j)).real (J.target j)

def changed (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ) (J : Pins.Request n)
    (j : Sym2 (Fin n)) :=
  marked B u.ψ (f j) ∨ j ∈ J.prescribed ∨ governed B u r.p f H k J j ∨
    precise B u r.p (f j) (j ∈ J.prescribed)

def draws (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (M : ℝ) (J : Pins.Request n) :=
  fresh B u r J.slot M ∘ f

def choices (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (f : Sym2 (Fin n) → LocalEdge P) (H : Full n) (k : ℕ) (d M : ℝ)
    (J : Pins.Request n) (j : Sym2 (Fin n)) : Set ℝ :=
  if marked B u.ψ (f j) then
    if block B u r J.slot (f j) then {0} else pass B u d M (f j)
  else allowed B u r.p d M (f j) (j ∈ J.prescribed) (governed B u r.p f H k J j) (J.target j)

theorem stable (fix : ¬changed B u r f H k J j) :
    law B u (f j) P.t₁ = draws B u r f M J j ∧
    (exceptions B u r.p d (f j))ᶜ ⊆ choices B u r f H k d M J j := by
  simp only [changed,not_or] at fix
  rw [draws,Function.comp_apply,fresh,ite_eq_right fix.1,choices,ite_eq_right fix.1,exceptions,
    ite_eq_right fix.1,allowed,window,ite_eq_right fix.2.2.2,ite_eq_right fix.2.1,
    ite_eq_right fix.2.2.1,inter_univ]
  exact ⟨rfl,fun _ x => ⟨mem_univ _,x⟩⟩

variable (req : Valid B u r f H b₀ J)

include h req in
theorem choices_meas (m : j ∈ H.edgeSet) : MeasurableSet (choices B u r f H k d M J j) := by
  unfold choices
  split
  · split
    · exact measurableSet_singleton _
    exact pass_meas h ..
  exact allowed_meas h fun x => (req.targets j m x).2.1

theorem choices_sub (stop : P.t₁ ≤ B.T) :
    choices B u r f H k d M J j ⊆ Iic B.T := by
  unfold choices
  split
  · split
    · exact singleton_subset_iff.mpr B.hT.le
    exact fun _ v => v.1.2.2.trans stop
  exact fun _ v => (good v.2).1.2.trans stop

end
end CoulombR12.Dates
