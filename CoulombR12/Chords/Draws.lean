import CoulombR12.Chords.Book
import CoulombR3.Section3.PlainProjected

/-! The pushforward of the selected product, including atoms, with its exact omitted mass. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Chords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}


open SimpleGraph Reduction
open FirstEquality (retained)
open Coordinates.Range (Given Mode)
open CoulombR12.Ordering (Result Permit)
variable {J₁ : H.coe.Subgraph} {ξ : J₁.verts} {opt : Option (Sym2 J₁.verts)}
    {G : SimpleGraph H.verts}
open FirstEquality (omitted project_times mem_label)
open TreeVolume (Ed Times label project)
open CoulombR12.Passages.Graph (sums)
variable {μ : Sym2 (Fin n) → Measure ℝ} {E : Set (Pins.Times n)} {R : Set (Times q₀)}
    {l : ℕ} {f : Sym2 (Fin n) → LocalEdge P} {a₀ : ℕ → ℝ}
    (sch : Dates.Schedule cal A w.p d M P)

def clock (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range)
    (i : ℕ) (M : ℝ) (f : Sym2 (Fin n) → LocalEdge P) :=
  Dates.fresh B A w i M ∘ f

lemma clock_finite (g : Graph.Setup P) (B : VlasovBackground) (A : Graph.Settings)
    (w : Coordinates.Range) (i : ℕ) (M : ℝ) (f : Sym2 (Fin n) → LocalEdge P)
    (j : Sym2 (Fin n)) :
    IsFiniteMeasure (clock B A w i M f j) :=
  Dates.fresh_finite g B A w i M _

include sch in
lemma clock_total (e : LocalEdge P) (i : ℕ) :
    Dates.fresh B A w i M e univ = ENNReal.ofReal (Graph.total B A e P.t₁) := by
  have g := sch.setup.actual B A e ⟨sch.date.le,le_rfl⟩
  let _ := sch.setup.finite B A e P.t₁
  rw [←Dates.fresh_total sch,←g,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

include sch in
theorem projection (s : q₀.tree ≤ H.coe) (f : Sym2 (Fin n) → LocalEdge P) (i : ℕ) :
    (Pins.timeProduct (clock B A w i M f) H).map (project q₀) =
      (∏ e ∈ omitted q₀, ENNReal.ofReal (sums B A f P.t₁ e)) •
      Measure.pi (clock B A w i M f ∘ label q₀) := by
  let _ := clock_finite sch.setup B A w i M f
  rw [project_times s]
  congr 1
  exact Finset.prod_congr rfl fun e _ => clock_total sch (f e) i

lemma project_meas (q₀ : Branch H) : Measurable (project q₀) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (label q₀ j)

include sch in
theorem projection_le (s : q₀.tree ≤ H.coe) (i : ℕ) (mr : MeasurableSet R)
    (sub : ∀ t ∈ E, project q₀ t ∈ R) :
    Pins.timeProduct (clock B A w i M f) H E ≤
      ENNReal.ofReal (∏ e ∈ omitted q₀, sums B A f P.t₁ e) *
        Measure.pi (clock B A w i M f ∘ label q₀) R := by
  have h := measure_mono (μ:=Pins.timeProduct (clock B A w i M f) H)
    (show E ⊆ project q₀ ⁻¹' R from fun _ x => sub _ x)
  rw [←Measure.map_apply (project_meas _) mr,projection sch s,smul_apply,smul_eq_mul] at h
  unfold sums at h ⊢
  rw [ENNReal.ofReal_prod_of_nonneg (fun e _ =>
    (sch.setup.total_pos B A (f e) ⟨sch.date.le,le_rfl⟩).le)]
  exact h

end
end CoulombR12.Chords
