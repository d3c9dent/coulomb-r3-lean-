import CoulombR12.Dates.Ready

/-! A common choice of constants before the particle number, without restricting graphs, times, monitor sizes or the stopped sample. -/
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

open Sync Monitor
open CoulombR3.Section4.Marginal (Free)
variable {F₀ : FlowData a T} {w₀ : Targets} {x : Free n}
    {cal₀ : Calibration F₀.base}

theorem stopped (F₀ : FlowData a T) (u : Settings) (bar : a = u.Tbar) (bt : u.Tbar ≤ 1)
    (r : Coordinates.Range) (delta : r.δ' ≤ r.p.deltaStar)
    {cal₀ : Calibration F₀.base} (supply : cal₀.Supply.{0} r.β) (tol : u.ε = cal₀.tol)
    (tiny : u.ψ < 1/1000) (fine : r.p.nu < u.ψ/10^8) (g : r.γ < u.ψ/2)
    (pp : ∀ ν ∈ Λ, 0 < ν) (member : r.p.nu ∈ Λ) (dp : 0 < d) (dl : d < r.p.nu) (D Z : ℝ) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Terminal r D Z n →
      ∀ {P : GroupSystem n} {w₀ : Targets} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n},
        Stopped F₀ r u D Z Λ w₀ hn hc x →
        Graph.Start F₀.base r r.c u.ψ (trial F₀.extended n) x.val →
        Graph.Output.{0} cal₀ r u C₁ C₂ Λ P ∧ Ready cal₀ u r.p Λ d M P ∧
        Stage F₀.base u r D Z P.t₁ hn (labels hn hc) := by
  obtain ⟨C₁,C₂,a₁,b₁,o⟩ := Graph.of_past.{0} (D:=D) (Z:=Z) r delta cal₀ u bt tol tiny g r.hc Λ
  refine ⟨C₁,C₂,a₁,b₁,?_⟩
  filter_upwards [ready (C₂:=C₂) F₀ u bar r supply tol ⟨fine,by linarith⟩ g a₁ pp member dp dl]
    with M z
  filter_upwards [o,z] with n bulk j term P w₀ hn hc x h start
  have out := bulk term (P:=P) ⟨h.past,_,_,trial F₀.extended n,x.val,P.t₁,h.orbit,start⟩
  exact ⟨out,j out,h.setup.toSetup,⟨h.pos.le,le_rfl⟩,(h.endpoint delta term).1⟩

end
end CoulombR12.Dates
