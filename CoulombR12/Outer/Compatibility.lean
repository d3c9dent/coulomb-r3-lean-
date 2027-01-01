import CoulombR12.Moments.Path
import CoulombR12.Outer.Order

/-! Compatibility with the synchronized paths of the actual reduction, including both kinds of prescribed removal. -/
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

include w in
theorem physical_mass (off : ¬marked B u.ψ e)
    (room : 4*r.α < min u.κ (10*u.a)) (small : a < r.α)
    (weight : P.N^(-a) ≤ Graph.total B u e P.t₁) :
    Graph.total B u e P.t₁ = Dates.mass B u e := by
  have lower := (Real.rpow_le_rpow_of_exponent_le w.data.jump.one
    (by linarith [r.ha] : -(4*r.α) ≤ -a)).trans weight
  exact (w.data.setup.fixed off lower room).trans (w.data.setup.real_end B u e)

namespace Span
variable (plan : Span B u f C Δ j₁ i₁ U V')
    (off : ∀ j ∈ A', ¬marked B u.ψ (f j))
    (sub : C ⊆ A') (part : ∀ j ∈ A', j ∈ H.edgeSet)
    (gap : Gap B u r f H l)
    (weight : ∀ j ∈ C, P.N^(-a) ≤ Graph.total B u (f j) P.t₁)
    (room : 4*r.α < min u.κ (10*u.a)) (small : a < r.α)
    (cut : a ≤ 1/10) (hk : constant cal u M ≤ K)
    (avoid : delete cal u r.p (f j₁) → j₁ ∉ S)
include w plan hk avoid off sub weight room small cut

theorem compatible : Moments.Compatible B u r K f H k (issue B u f l A' j₁ i₁ U V' S) := by
  intro j _ _ governed x hx
  by_cases eq : j = j₁
  · subst j
    have keep : ¬delete cal u r.p (f j₁) := fun h => avoid h governed.1
    have o := off _ (sub plan.ext)
    have m := weight _ plan.ext
    have n := m.trans_eq (physical_mass w o room small m)
    rcases governed.2.2 with ⟨iso,_⟩ | light
    · simp only [issue,ite_true] at hx
      exact flexible_pin w o iso ((Real.rpow_le_rpow_of_exponent_le w.data.jump.one
        (neg_le_neg cut)).trans n) (fun y => keep (.inl y)) hk ((plan.intervals w.data.setup).1 hx)
    exact (keep (.inr light)).elim
  exact flexible w ((bound cal u M).1.trans hk) (plan.remaining w.data.setup eq hx)

include gap part in
theorem program (size : A'.card ≤ b₀) (k : ℕ) (Z : ℝ) (hn : 3 ≤ n) :
    let v := issue B u f l A' j₁ i₁ U V' S
    Valid B u r f H b₀ v ∧ Moments.Compatible B u r K f H k v ∧
      ∀ τ ∈ admitted B u r f H k b₀ d M Z v hn,
        Δ/3 ≤ |τ j₁-τ i₁| ∧ ∀ j ∈ C,
          τ j ∈ decile B u (f j) ∧ (j ≠ j₁ → τ j ∈ Dates.middle B u (f j)) ∧
          (Isolated B (f j) u.ε → P.N^(-u.ψ/100) ≤ primary (f j) → τ j ∈ band (f j) M) := by
  intro v
  have ok : Valid B u r f H b₀ v := plan.valid w off gap size
  refine ⟨ok,plan.compatible w off sub weight room small cut hk avoid,fun τ t =>
    ⟨plan.gap_time sub part ok t,fun j m => ?_⟩⟩
  have x := plan.control part ok t w.data.setup j (sub m)
  exact ⟨x.1,x.2,fun iso height => span_band w (off j (sub m)) iso height
    ((Real.rpow_le_rpow_of_exponent_le w.data.jump.one (neg_le_neg cut)).trans (weight j m)) x.1⟩

end Span


end
end CoulombR12.Outer
