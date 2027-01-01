import CoulombR12.Dates.Schedule

/-! Both kinds of tail bounds, uniformly for all prefixes at the stated scales and all the marked height gaps. -/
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
structure Ready (cal : Calibration B) (u : Settings) (p : LocalTestParams)
    (Λ : Finset ℝ) (d M : ℝ) (P : GroupSystem n) : Prop extends Schedule cal u p d M P where
  test : Before B P u.Tbar u.A u.ψ u.ε Λ
  jump : Marks.Jump cal Λ u.ψ P.N
  scale : ∀ ν ∈ Λ, cal.theta^2 ≤ P.N^ν
  span : M ≤ P.N^d
  prepared : Prepared cal P u.Tbar u.A u.ψ p
  floor : ∀ e : LocalEdge P, P.N^(-(1/3:ℝ)) ≤ e.initialScale
  facts : ∀ e : LocalEdge P, ¬marked B u.ψ e → Isolated B e u.ε →
    Mixed.Inputs.Facts e u.ψ (cell B.T B.L0) (touch B u.ψ e)

namespace Ready
variable (s : Ready cal u p Λ d M P)
include s

theorem apart {q : Sym2 (Fin n)} {l : ℕ}
    (support : ∀ v ∈ Λ, 0 < v) (hit : Scales.levels r l ∈ Λ)
    (a : Gap B u r f H l) (m : q ∈ H.edgeSet) (tag : marked B u.ψ (f q))
    (out : ¬block B u r l (f q)) : Separate B u (Scales.levels r l) (f q) :=
  Extraction.separate support hit s.test s.jump (s.scale _ hit)
    (s.cert _ (s.marks _ tag)) a m tag out

theorem central (sep : Separate B u ν e) (small : d ≤ ν) :
    (physical B u e).real (band e M)ᶜ ≤ mass B u e/100 :=
  (Peak.tails s.setup s.paid (peak_separate (s.cert _ (s.marks _ sep.tag))
    s.jump.one sep s.dp small) u).2

end Ready

theorem speeds (cal : Calibration B) (pp : ∀ ν ∈ Λ, 0 < ν) :
    ∀ᶠ N : ℝ in atTop, ∀ ν ∈ Λ, cal.theta^2 ≤ N^ν :=
  (eventually_all_finset Λ).mpr (fun ν hv => by
    simpa using Repeat.power (pp ν hv) (sq_nonneg cal.theta))

variable {C₁ C₂ : ℝ}
theorem ready (F : FlowData a T) (u : Settings) (bar : a = u.Tbar) (r : Coordinates.Range)
    {A : Calibration F.base} (supply : A.Supply.{0} r.β) (tol : u.ε = A.tol)
    (fine : Mixed.Fine r.p u.ψ) (g : r.γ < u.ψ/2) (cp : 0 < C₁)
    (pp : ∀ ν ∈ Λ, 0 < ν) (member : r.p.nu ∈ Λ) (dp : 0 < d) (dl : d < r.p.nu) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Graph.Output.{0} A r u C₁ C₂ Λ P → Ready A u r.p Λ d M P := by
  have c := tendsto_natCast_atTop_atTop (R:=ℝ)
  have tiny : d < 1/3 := by linarith [fine.fine,fine.tiny]
  filter_upwards [fees A dp tiny] with M pay
  filter_upwards [Marks.prepare supply fine pp member g u.ap u.tp cp.le,
    Marks.supply (β:=r.β) A u.pp g cp.le u.ap,
    c.eventually (jump_list A u.pp pp), c.eventually (speeds A pp),
    c.eventually ((tendsto_rpow_atTop dp).eventually_ge_atTop M),
    pointwise F.base u r.β dp, nearby F u bar r.p dl,
    c.eventually pay, c.eventually (Pins.shift_cost F.base.hT dp)] with
    n pre su ju scale span point close pay shift P h
  have x := h.priorData
  obtain ⟨Ω,inst,S,z,s,H⟩ := x.data
  have q := pre x
  have G : Graph.Setup P := ⟨x.tests.h0,x.tests.three⟩
  have stop : P.t₁ ≤ F.base.T := H.physical.2.2.2.1.le.trans H.physical.2.1
  have app := supply H.physical H.bulk.2.1
  have local' : Angles.Local F.base P u.ε u.Tbar u.A r.p := tol.symm ▸ q.actual
  rw [←q.eq] at su ju scale span pay shift
  have hn : 3 ≤ n := by
    have k := G.n₃
    rw [q.eq] at k
    exact_mod_cast k
  refine ⟨⟨G,q.eq,stop,q.pos,dp,pay,shift,
    fun e => point e G q.eq stop (Pins.point_view H.physical H.bulk.2.1 e),
    fun e y => app e (tol ▸ y),?_,h.iso,close G q.eq stop local',local'⟩,
    tol.symm ▸ x.tests,ju,scale,span,q,fun e => (H.trace hn e).1,fun e off iso =>
    x.tests.facts H ju su (x.ordinary e) off (tol ▸ iso) (app e (tol ▸ iso))⟩
  intro e off hi
  have iso : Isolated F.base e A.tol := tol ▸ hi.1
  exact peak_off (app e iso) ju.one u.pp (by linarith [fine.tiny]) hi.2.1
    (x.tests.facts H ju su (x.ordinary e) off iso (app e iso)).cap
    (by linarith [fine.fine])

end
end CoulombR12.Dates
