import CoulombR12.Returns.Selected
import CoulombR12.Monitor.Charges

/-! Reduction to the five distinct first-occurrence probability
estimates. The initial law, common stop and deterministic endpoint
estimates have already been accounted for. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit CoulombR3.Section2.PrefixMass
namespace CoulombR12.Monitor
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
open Passages
variable {n : ℕ} {B : IntervalBackground} {y : State n} {i j : Fin n}
  {N C T Tbar A ψ c β γ r v s t Q a b L D : ℝ} {p : LocalTestParams} {P : GroupSystem n}
  {e f : LocalEdge P} {u : Graph.Settings} {r₁ : Coordinates.Range}

open Initial (background)
open Marks Sync
open CoulombR3.Section4.Marginal (Free)
variable {F : FlowData a T} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n}
    {Z : ℝ} {Λ : Finset ℝ} {l : Sym2 (Fin n) → LocalEdge P}

variable {w : Targets}

open FirstEquality
open Stop (Gauge Detect Pairs asEdge fixed_pair)
variable {Q₀ : Free n → GroupSystem n} {e₀ : (x : Free n) → LocalEdge (Q₀ x)}
    {t₀ : Free n → ℝ} {ℓ : ℝ}

variable {S : Set (State n)} {h : Survey F u Q₀} {R : h.Record r₁ D Z Λ w}


namespace Observation
variable (o : Observation F r₁ u D Z Λ w b S)

def equal (x : S) := ∃ j ∈ Finset.range (5*r₁.K),
  Graph.rank (background F) u D Z o.hn (labels o.hn (o.hc x)) j (o.paths x).t₁ =
    boundAt r₁ n j
def physical (x : S) := localHit r₁ T u.Tbar u.A (o.paths x) (o.paths x).t₁
def cycle (x : S) := loops (· ≤ ·) F r₁ u (labels o.hn (o.hc x)) (o.paths x).t₁
def pair (x : S) := ∃ e : LocalEdge (o.paths x),
  occurs (background F) u.Tbar u.A u.ψ u.ε Λ e (o.paths x).t₁
def launch (x : S) := launching F u w (labels o.hn (o.hc x)) (o.sample x) (o.paths x).t₁

theorem cases (delta : r₁.δ' ≤ r₁.p.deltaStar) (term : Graph.Terminal r₁ D Z n) (x : S)
    (m : o.hit x) : o.equal x ∨ o.physical x ∨ o.cycle x ∨ o.pair x ∨ o.launch x :=
  m.imp_left ((o.first x).at_rank delta term)

end Observation

open Returns
variable {E : ∀ n, State n → Prop} {ε : ℝ} {W : Weights}

variable {w₀ : ℕ → Targets}

structure Costs (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (D Z : ℝ) (Λ : Finset ℝ) (w₀ : ℕ → Targets) (b : ℝ) (E : ∀ n, State n → Prop) : Prop where
  equal : Charge F r u D Z Λ w₀ b E Observation.equal
  physical : Charge F r u D Z Λ w₀ b E Observation.physical
  cycle : Charge F r u D Z Λ w₀ b E Observation.cycle
  pair : Charge F r u D Z Λ w₀ b E Observation.pair
  launch : Charge F r u D Z Λ w₀ b E Observation.launch

theorem Costs.hit (h : Costs F r₁ u D Z Λ w₀ b E) (delta : r₁.δ' ≤ r₁.p.deltaStar)
    (term : ∀ᶠ n : ℕ in atTop, Graph.Terminal r₁ D Z n) :
    Charge F r₁ u D Z Λ w₀ b E Observation.hit := by
  obtain ⟨p,k,l⟩ := h.equal.add (h.physical.add (h.cycle.add (h.pair.add h.launch)))
  refine ⟨p,k,?_⟩
  filter_upwards [l,term] with n c d S o g
  exact le_trans (measure_mono (image_mono (fun x => o.cases delta d x))) (c o g)

theorem strong (h : Costs F r₁ u D Z Λ w₀ b E) (hw : Admissible W F.toDensity)
    (p : Initial.limits F r₁ u) (bp : 0 < b) (fl : Scales.Floor r₁ b)
    (q : High F.extended (fun _ => Initial.tested F.extended r₁.β r₁.γ r₁.c))
    (extra : High F.extended E) (v : ∀ᶠ n in atTop, (w₀ n).Valid) (ub : u.Tbar ≤ T) (dp : 0 < D)
    (delta : r₁.δ' ≤ r₁.p.deltaStar) (hd : r₁.δ < ε) (hg : 4*r₁.γ < ε)
    (term : ∀ᶠ n : ℕ in atTop, Graph.Terminal r₁ D Z n) : Rates.Proposition F ε := by
  exact Strong.proposition F ⟨r₁,u,D,Z,Λ,dp,delta,hd,hg,term,
    (h.hit delta term).paid (entries F r₁ u hw p bp q) extra v ub fl⟩

end
end CoulombR12.Monitor
