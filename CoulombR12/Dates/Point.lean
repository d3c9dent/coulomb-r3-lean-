import CoulombR12.Extraction.Gap

/-! The actual support and point-scale exclusion on a stopped prefix, for every two-label view supplied by the bulk theorem. -/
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

abbrev physical (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  e.omega B.T u.Tbar u.A
abbrev mass (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  (physical B u e).real univ
def domain (u : Settings) (e : LocalEdge P) :=
  Icc (-P.pulseInitialWindow e.left e.right u.Tbar) P.t₁
def failure (B : VlasovBackground) (u : Settings) (d : ℝ) (e : LocalEdge P) :=
  {t | Pins.scaleBudget P.N d (mass B u e) < Pins.scaleAt e t}

include h in
theorem failure_meas (B : VlasovBackground) (u : Settings) (d : ℝ) (e : LocalEdge P) :
    MeasurableSet (failure B u d e) :=
  measurableSet_lt measurable_const (Pins.scale_cont e h.h0).measurable

include h in
theorem domain_full (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :
    (physical B u e).real (domain u e)ᶜ = 0 := by
  have l := h.omega B u e
  let _ := l.finite
  let a := -P.pulseInitialWindow e.left e.right u.Tbar
  have sub : (domain u e)ᶜ ⊆ Iic a ∪ (Iic P.t₁)ᶜ := by
    intro x g
    by_cases b : x ≤ a
    · exact .inl b
    exact .inr (fun v => g ⟨(not_le.mp b).le,v⟩)
  have r := (measureReal_mono (μ:=physical B u e) sub).trans (measureReal_union_le _ _)
  unfold physical at r
  rw [measureReal_compl measurableSet_Iic,← Sync.cdf,← Sync.cdf,l.left,l.right] at r
  exact le_antisymm (by linarith) measureReal_nonneg

def Pointwise (B : VlasovBackground) (u : Settings) (β d : ℝ) (n : ℕ) :=
  ∀ {P : GroupSystem n} (e : LocalEdge P),
    Graph.Setup P → P.N = n → P.t₁ ≤ B.T → Pins.PointView B β e →
    (physical B u e).real (failure B u d e) ≤ P.N^(-d)*mass B u e/4

theorem pointwise (B : VlasovBackground) (u : Settings) (β : ℝ) (dp : 0 < d) :
    ∀ᶠ n : ℕ in atTop, Pointwise B u β d n := by
  obtain ⟨D,dp',raw⟩ := outreach (bulkKStar β) B.L0 1 B.C0 B.Emax B.hL0 zero_le_one
    (zero_lt_one.trans_le B.hC0) B.hEmax
  obtain ⟨n₂,small⟩ := bulk_exists_log_pow_le_rpow dp 3 (4*D/u.A) (by positivity [u.ap])
  filter_upwards [eventually_ge_atTop n₂] with n k P e h size stop v
  obtain ⟨m,hm,U,i,j,N,t,L,G,C₀,M,sim,eq,out⟩ := v
  have pos := (h.omega B u e).pos
  let b := Pins.scaleBudget P.N d (mass B u e)
  have bp : 0 < b := by unfold b Pins.scaleBudget mass physical; positivity [P.hN]
  have st : U.t₁ ≤ B.T := t.trans_le stop
  have y := raw m hm U L G C₀ M i j sim B.T u.Tbar u.A b B.hT st u.tp u.ap bp
  rw [← eq,← out,N] at y
  exact y.trans (Pins.point_bound P.hN pos u.ap (by rw [size]; exact small n k))

end
end CoulombR12.Dates
