import CoulombR12.ChosenTimes.Retained

/-! Graph selection with changed laws, simultaneous prescriptions and control of new stamps without a first stopping time assumption. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ChosenTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 SimpleGraph
open Passages Angles Individual Graph Extraction Dates Sync
open FirstEquality (Gaps)
variable {n k b q : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P : GroupSystem n} {u : Settings} {r : Coordinates.Range}
    {Λ : Finset ℝ} {d M Z c C ε W : ℝ} {e : Sym2 (Fin n)}
    {hn : 3 ≤ n} {H I : Full n} {f : Sym2 (Fin n) → LocalEdge P}
    {a₀ s₀ : ℕ → ℝ} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

/-- Lemma l:goodtimes. The original rank equality and specified seed
alternatives are both quantified by aim. The factor on a graph with m
edges is 40^m. Its new stamp variation bound depends only on Z and the
bounds on the prescriptions and the lengths of the short cycles. -/
theorem lemma_goodtimes (supply : D.Supply.{0} r.β) (gaps : Gaps r)
    (pp : ∀ ν ∈ Λ, 0 < ν) (list : ∀ i ≤ r.g, Scales.levels r i ∈ Λ)
    (dp : 0 < d) (ds : d < Scales.levels r (r.g+1)/100000)
    (ep : 0 < ε) (es : ε < r.α/10) (q : ℕ) :
    ∀ᶠ Z : ℝ in atTop, ∀ c : ℝ, 0 < c → c < selectionCut29 ε →
    ∀ u : Settings, u.ε = D.tol → u.ψ < 1/1000 → r.γ < u.ψ/2 →
    r.p.nu < u.ψ/10^8 → ∀ C : ℝ, 0 < C →
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {hn : 3 ≤ n},
    Marks.Prefix.{0} D P r.β r.γ u.A C u.Tbar u.ψ Λ r.p →
    ∀ f : Sym2 (Fin n) → LocalEdge P, controlled r B u c Z hn f P.t₁ →
    ∀ (I : Full n) (a₀ s₀ : ℕ → ℝ), aim r B u c Z P.t₁ hn f q I a₀ s₀ →
    Retained B u r hn f d M ε c Z I a₀ s₀ := by
  have slots : Dates.Slots r Λ d := ⟨pp,list,Scales.slots r dp ds⟩
  filter_upwards [Extraction.select r gaps q ep es dp] with Z z c cp cs u tol small gam fine C hp
  filter_upwards [WordBounds.ready B u r supply tol ⟨fine,by linarith⟩
    small gam hp pp slots.member dp slots.less] with M get
  filter_upwards [get,z c cp cs,changes D u r.p (by linarith [u.pp]) slots.less.le]
    with n make choose change P hn x f ctrl I a₀ s₀ mode
  have s := make x
  have st : Stage B u r c Z P.t₁ hn f := ⟨s.setup,⟨s.date.le,le_rfl⟩,ctrl⟩
  rw [←s.size] at change
  exact retain s (goodtimes s change slots st
    (choose st (s.toSchedule.admissible f) _ _ _ mode))

end
end CoulombR12.ChosenTimes
