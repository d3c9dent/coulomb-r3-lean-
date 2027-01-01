import CoulombR12.WordBounds.Window

/-! Uniform preparation from physical prefix data with no restrictions on the choice of the marked interior. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.WordBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section3
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open CoulombR3.Section1 ExteriorBounds

open CoulombR3.Section3 Repeat Sync Repetition Coordinates
open Passages Angles
variable {n r : ℕ} {B : VlasovBackground} {D : Calibration B}
    {P Q : GroupSystem n} {A : Graph.Settings} {w : Coordinates.Range}
    {T : Twin P Q} {Λ : Finset ℝ} {d M C N : ℝ} {e : Sym2 (Fin n)}
    {v : LocalEdge Q}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Scales.levels
open Graph
variable {hn : 3 ≤ n} {j : Fin (blockCount n)} {β ε b Z D₀ a σ : ℝ}
    {H : Full n} {f : Sym2 (Fin n) → LocalEdge P} {F : FlowData a σ}
    {cal : Calibration F.base}
open Reduction.Blocks Exterior
open Centres (Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

open Dates Marks Individual Extraction
variable {C₁ : ℝ}

theorem ready_at (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    {A : Calibration B} (supply : A.Supply.{0} r.β) (tol : u.ε = A.tol)
    (fine : Mixed.Fine r.p u.ψ) (narrow : u.ψ < 1/1000) (g : r.γ < u.ψ/2) (cp : 0 < C₁)
    (pp : ∀ ν ∈ Λ, 0 < ν) (member : r.p.nu ∈ Λ) (dp : 0 < d) (dl : d < r.p.nu)
    (pay : ∀ᶠ N : ℝ in atTop, Fees A M d N) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Marks.Prefix.{0} A P r.β r.γ u.A C₁ u.Tbar u.ψ Λ r.p → Ready A u r.p Λ d M P := by
  have c := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [Marks.prepare supply fine pp member g u.ap u.tp cp.le,
    Marks.supply (β:=r.β) A u.pp g cp.le u.ap,
    c.eventually (jump_list A u.pp pp), c.eventually (speeds A pp),
    c.eventually ((tendsto_rpow_atTop dp).eventually_ge_atTop M),
    pointwise B u r.β dp, WordBounds.close B u r.p dl,
    c.eventually pay, c.eventually (Pins.shift_cost B.hT dp),
    all_isolated.{0} (Tbar:=u.Tbar) (Λ:=Λ) B r.β u.pp narrow g cp.le u.ap A.ep] with
    n pre su ju scale span point close pay shift iso P x
  obtain ⟨Ω,inst,S,z,s,H⟩ := x.data
  have q := pre x
  have G : Graph.Setup P := ⟨x.tests.h0,x.tests.three⟩
  have stop : P.t₁ ≤ B.T := H.physical.2.2.2.1.le.trans H.physical.2.1
  have app := supply H.physical H.bulk.2.1
  have local' : Angles.Local B P u.ε u.Tbar u.A r.p := tol.symm ▸ q.actual
  rw [←q.eq] at su ju scale span pay shift
  have hn : 3 ≤ n := by
    have k := G.n₃
    rw [q.eq] at k
    exact_mod_cast k
  refine ⟨⟨G,q.eq,stop,q.pos,dp,pay,shift,
    fun e => point e G q.eq stop (Pins.point_view H.physical H.bulk.2.1 e),
    fun e y => app e (tol ▸ y),?_,(tol.symm ▸ (iso H x.tests)),close G q.eq stop local',local'⟩,
    tol.symm ▸ x.tests,ju,scale,span,q,fun e => (H.trace hn e).1,fun e off iso =>
    x.tests.facts H ju su (x.ordinary e) off (tol ▸ iso) (app e (tol ▸ iso))⟩
  intro e off hi
  have iso : Isolated B e A.tol := tol ▸ hi.1
  exact peak_off (app e iso) ju.one u.pp (by linarith [fine.tiny]) hi.2.1
    (x.tests.facts H ju su (x.ordinary e) off iso (app e iso)).cap
    (by linarith [fine.fine])

theorem ready (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    {A : Calibration B} (supply : A.Supply.{0} r.β) (tol : u.ε = A.tol)
    (fine : Mixed.Fine r.p u.ψ) (narrow : u.ψ < 1/1000) (g : r.γ < u.ψ/2) (cp : 0 < C₁)
    (pp : ∀ ν ∈ Λ, 0 < ν) (member : r.p.nu ∈ Λ) (dp : 0 < d) (dl : d < r.p.nu) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n},
      Marks.Prefix.{0} A P r.β r.γ u.A C₁ u.Tbar u.ψ Λ r.p → Ready A u r.p Λ d M P := by
  have tiny : d < 1/3 := by linarith [fine.fine,fine.tiny]
  filter_upwards [Dates.fees A dp tiny] with M pay
  exact ready_at B u r supply tol fine narrow g cp pp member dp dl pay

end
end CoulombR12.WordBounds
