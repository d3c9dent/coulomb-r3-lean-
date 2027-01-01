import CoulombR12.Dates.Changes

/-! Ordinary edge cost including the interquartile or prescribed interval, the fixed band and the earlier exclusions. -/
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

def middle (B : VlasovBackground) (u : Settings) (e : LocalEdge P) := core B u e (1/4) (3/4)

include h in
theorem middle_mass (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :
    mass B u e / 2 ≤ (physical B u e).real (middle B u e) := by
  have a := h.omega B u e
  let _ := a.finite
  let q := Sync.edgeQ e B.T u.Tbar u.A P.t₁
  have sub : Iic (q (3/4)) ⊆ Iic (q (1/4)) ∪ middle B u e := by
    intro x hx
    by_cases h : x ≤ q (1/4)
    · exact .inl h
    exact .inr ⟨(not_le.mp h).le,hx⟩
  have z := (measureReal_mono (μ:=physical B u e) sub).trans (measureReal_union_le _ _)
  have lo : (physical B u e).real (Iic (q (1/4))) = (1/4)*mass B u e :=
    a.full (by norm_num : (1/4:ℝ) ∈ Icc 0 1)
  have hi : (physical B u e).real (Iic (q (3/4))) = (3/4)*mass B u e :=
    a.full (by norm_num : (3/4:ℝ) ∈ Icc 0 1)
  rw [lo,hi] at z
  linarith

def precise (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (e : LocalEdge P) (pr : Prop) :=
  centred B u e ∧ (pr ∨ acute B u p e)

def window (B : VlasovBackground) (u : Settings) (p : LocalTestParams)
    (M : ℝ) (e : LocalEdge P) (pr sy : Prop) (U : Set ℝ) :=
  (if pr then U else if sy then middle B u e else univ) ∩
    (if precise B u p e pr then band e M else univ)

def allowed (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (d M : ℝ)
    (e : LocalEdge P) (pr sy : Prop) (U : Set ℝ) :=
  (window B u p M e pr sy U) \ (excluded B u p d e)

variable {pr sy : Prop} (s : Schedule cal u p d M P)

include h in
theorem allowed_meas (m : pr → MeasurableSet U) :
    MeasurableSet (allowed B u p d M e pr sy U) := by
  refine MeasurableSet.diff (MeasurableSet.inter ?_ ?_) (excluded_meas h ..)
  · split
    · exact m ‹pr›
    split
    · exact measurableSet_Icc
    exact MeasurableSet.univ
  split
  · exact band_meas ..
  exact MeasurableSet.univ

include s in
theorem ordinary_pay (off : ¬marked B u.ψ e) (sy : Prop)
    (lo : pr → mass B u e / 20 ≤ (physical B u e).real U) :
    (law B u e P.t₁).real univ ≤ 40 * (law B u e P.t₁).real (allowed B u p d M e pr sy U) := by
  let _ := (s.setup.omega B u e).finite
  have nn : 0 ≤ mass B u e := measureReal_nonneg
  rw [s.restricted off,s.restricted off,mul_left_comm (40:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (s.setup.ratio_lb B u e ⟨s.date.le,le_rfl⟩))
  apply Pins.reserve
  · let V := if pr then U else if sy then middle B u e else univ
    have g : mass B u e / 20 ≤ (physical B u e).real V := by
      unfold V
      split
      · exact lo ‹pr›
      split
      · linarith [middle_mass s.setup B u e]
      change mass B u e / 20 ≤ mass B u e
      linarith
    change mass B u e ≤ 30 * (physical B u e).real (V ∩ _)
    split
    next t =>
      have sub : V ⊆ V ∩ band e M ∪ (band e M)ᶜ :=
        fun x hx => (em (x ∈ band e M)).imp (fun y => ⟨hx,y⟩) id
      have z := (measureReal_mono (μ:=physical B u e) sub).trans (measureReal_union_le _ _)
      linarith [(Peak.tails s.setup s.paid (s.primary e off t.1) u).2]
    rw [inter_univ]
    linarith
  change _ ≤ mass B u e
  linarith [s.loss off,mul_le_mul_of_nonneg_right s.paid.tiny nn]

end
end CoulombR12.Dates
