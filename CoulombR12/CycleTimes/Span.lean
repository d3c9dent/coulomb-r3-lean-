import CoulombR12.CycleTimes.Diameter
import CoulombR12.CycleTimes.Recent

/-! Lemma l:span. Uniform quantile separation and width bounds from the stopped physical prefix. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTimes
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph
open scoped Interval RealInnerProductSpace
open Passages Marks Graph Angles Individual Dates Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open Moments (clock spread spread_pos quart)
variable {n g k R : ℕ} {N D Z d a t b c α β ψ ε ν L K M γ C δ : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {u : Settings}
    {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {G : SimpleGraph (Fin n)} {i : Sym2 (Fin n)}

attribute [local irreducible] Sync.size
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Separated (q : Sym2 (Fin n) → ℝ → ℝ) (S : Finset (Sym2 (Fin n))) :=
  let Δ := diam (⋃ e ∈ S, interquartileInterval q e)
  ∃ e ∈ S, ∃ j ∈ S, e ≠ j ∧
    ((∀ x ∈ quantileInterval q e (1/10) (1/5), ∀ y ∈ quantileInterval q j (1/2) (3/5),
      Δ / 3 ≤ y - x) ∨
     (∀ x ∈ quantileInterval q e (4/5) (9/10), ∀ y ∈ quantileInterval q j (2/5) (1/2),
      Δ / 3 ≤ x - y))

structure Span (cal : Calibration B) (u : Settings) (p : LocalTestParams) (M : ℝ)
    (P : GroupSystem n) : Prop where
  setup : Graph.Setup P
  time : P.t₁ ≤ B.T
  localTests : Local B P u.ε u.Tbar u.A p
  cycles : ∀ (f : Sym2 (Fin n) → LocalEdge P) (S : Finset (Sym2 (Fin n))),
    loopSet ⊤ S → Separated (clock B u ∘ f) S
  lower : ∀ e : LocalEdge P, Isolated B e u.ε →
    duration e ≤ 2*spread cal u * Real.log P.N^2 * quart B u e
  centre : ∀ e : LocalEdge P, ¬marked B u.ψ e → Isolated B e u.ε →
    P.N^(-u.ψ/100) ≤ primary e → Outer.decile B u e ⊆ band e M
  nearby : ∀ e : LocalEdge P, recent B u p e → RecentWindow B u e

/-- No table of reduction parameters is needed for the quantile conclusions. -/
theorem lemma_span (supply : cal.Supply.{u} β) (tol : u.ε = cal.tol)
    (fine : Mixed.Fine p u.ψ) (pp : ∀ ν ∈ Λ, 0 < ν) (member : p.nu ∈ Λ)
    (gam : γ < u.ψ/2) (cp : 0 ≤ C) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Marks.Prefix.{u} cal P β γ u.A C u.Tbar u.ψ Λ p → Span cal u p M P := by
  have tiny : p.nu < 1/3 := by linarith [fine.tiny,fine.fine]
  obtain ⟨N₀,late⟩ := window B u p
  filter_upwards [fees cal p.hnu_pos tiny] with M hm
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [Marks.prepare supply fine pp member gam u.ap u.tp cp,
    Marks.supply (β:=β) cal u.pp gam cp u.ap,cast.eventually hm,
    cast.eventually (jump_list cal u.pp pp),cast.eventually (eventually_ge_atTop N₀)]
    with n prep su fee jump large P x
  obtain ⟨Ω,inst,S,z,s,H⟩ := x.data
  have q := prep x
  have h : Graph.Setup P := ⟨x.tests.h0,x.tests.three⟩
  have stop : P.t₁ ≤ B.T := H.physical.2.2.2.1.le.trans H.physical.2.1
  have app := supply H.physical H.bulk.2.1
  have tests : Local B P u.ε u.Tbar u.A p := tol.symm ▸ q.actual
  rw [←q.eq] at su fee jump large
  refine ⟨h,stop,tests,?_,fun e y => width u h (app e (tol ▸ y)),?_,?_⟩
  · intro f S hS
    have cnt := loop_card hS
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    unfold Separated
    rw [diameter (clock B u ∘ f) (fun i => mono h B u (f i)) _ ne]
    exact separated h B u f S cnt
  · intro e off iso hi
    have v : Isolated B e cal.tol := tol ▸ iso
    exact central h u fee (peak_off (app e v) jump.one u.pp (by linarith [fine.tiny]) hi
      (x.tests.facts H jump su (x.ordinary e) off v (app e v)).cap
      (by linarith [fine.fine,p.hnu_pos]))
  intro e rec'
  exact late e large h.h0 stop rec'.2
    (((tests.classes e).resolve_left rec'.1).resolve_left rec'.2.not_ge).2

end
end CoulombR12.CycleTimes
