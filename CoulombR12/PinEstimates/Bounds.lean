import CoulombR12.PinEstimates.Draw

/-! Explicit estimates for regular and angular forest edges, all removal types, and the time integral of the whole synchronized path. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinEstimates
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
open Moments Marks
open CoulombR3.Section2.Particles
open Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (common pin both charge regularAt touching edge synchronized pathIntegral)
variable {Q : GroupSystem n} {l : ℕ} {J' : Pins.Request n}
    {a b' K : ℝ} {C₁ : ℝ} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {L : Finset (Sym2 H.verts)} {i : Sym2 H.verts}
    {cal : Calibration B}

/-- Pointwise estimates for all three classes of insertions in Lemma l:pinmoments.
Angular agreement is only used at the specific nonpaired edge being estimated. -/
structure Bounds (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (l k : ℕ) (M a b' : ℝ) (H : Full n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (hc' : Q.cls = fun _ => 0) (J J' : Pins.Request n) (τ : Pins.Times n) : Prop where
  forest : ∀ j ∈ H.edgeSet,
    ¬block B u r l (labels hn hc j) → ¬block B u r l (labels hn hc' j) →
    (matched B u (Scales.params r l) (labels hn hc j) ↔ matched B u (Scales.params r l) (labels hn hc' j)) →
    let x := τ j
    let e := labels hn hc j
    let f := labels hn hc' j
    let W := PinMoment.window (Scales.params r l) n (min P.t₁ Q.t₁) (pin x)
    (¬matched B u (Scales.params r l) e → PinMoment.both e f (common P Q) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).chi/2)) ∧
    (matched B u (Scales.params r l) e → PinMoment.both e f (common P Q) (pin x) ≤ 4*Moments.constant cal M ∧
      PinMoment.both e f (common P Q \ W) (pin x) ≤ (n:ℝ)^(-(Scales.params r l).nu) ∧
      ∑ i ∈ touching j, charge (labels hn hc i) (labels hn hc' i) W ≤ 4*(n:ℝ)^(-10*(Scales.params r l).chi))
  removed : ∀ (e : LocalEdge P) (e' : LocalEdge Q),
    (Graph.total B u e P.t₁ ≤ P.N^(-a) → Graph.total B u e' Q.t₁ ≤ Q.N^(-a) →
      charge e e' (common P Q) ≤ 4*u.A*Real.log n*(n:ℝ)^(-a)) ∧
    (Graph.total B u e P.t₁ ≤ P.N^b' → Graph.total B u e' Q.t₁ ≤ Q.N^b' →
      charge e e' (common P Q) ≤ 4*u.A*Real.log n*(n:ℝ)^b' ∧ regularAt r.p e e') ∧
    ((e.dStar u.Tbar).real univ ≤ P.N^(-r.p.a/2) → (e'.dStar u.Tbar).real univ ≤ Q.N^(-r.p.a/2) →
      charge e e' (common P Q) ≤ 4*(n:ℝ)^(-r.p.a/2)) ∧
    (Isolated B e u.ε → Isolated B e' u.ε → primary e ≤ P.N^(-u.ψ/100) →
      primary e' ≤ Q.N^(-u.ψ/100) → charge e e' (common P Q) ≤ 4*cal.K3*(n:ℝ)^(-u.ψ/100))
  cycle : ∀ (L : Finset (Sym2 H.verts)) (i : Sym2 H.verts),
    Chord B u a H hn hc L i → Chord B u a H hn hc' L i → L.card ≤ k →
    synchronized H J.sync L i → synchronized H J'.sync L i →
    (∀ j ∈ L, ¬marked B u.ψ (edge H hn hc j) ∧ ¬marked B u.ψ (edge H hn hc' j)) ∧
    pathIntegral τ H hn hc hc' L i ≤ (n:ℝ)^(-3*a/2)

theorem estimates (w : Lane cal u r Λ d M l P) (v : Lane cal u r Λ d M l Q)
    (comp : Moments.Comparison cal u r n) (hb : b' ≤ r.p.nu)
    (lim : Limits (Scales.params r l) cal u k (Outer.constant cal u M) d a n)
    (x : Draw cal u r l k b d M Z H hn hc J τ) (y : Draw cal u r l k q d M Z H hn hc' J' τ) :
    Bounds cal u r l k M a b' H hn hc hc' J J' τ := by
  refine ⟨?_,Moments.removed w v comp hb,?_⟩
  · intro j m off off' agree
    exact Moments.forest w v hn hc hc' j (x.allowed w m off) (y.allowed v m off') agree
  intro L i ch ch' cnt sy sy'
  exact syncmoment w v lim (x.sheet w ch sy lim.size.le lim.caps)
    (y.sheet v ch' sy' lim.size.le lim.caps) ch ch' cnt (sync L i) (sync L i)

end
end CoulombR12.PinEstimates
