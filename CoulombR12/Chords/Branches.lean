import CoulombR12.Chords.Price

/-! R12 reduction to tree times in the plain and specified sums, before exterior integration. -/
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
variable {W : ℝ} {B₁ : ℝ≥0∞} {D₀ : Finset (Ed q₀)}
    (slot : i ≤ w.g) (zeta : A.ζ = w.ζ)

def loss (n : ℕ) (ζ : ℝ) (t : ℕ) := ENNReal.ofReal ((n:ℝ)^(ζ * (t:ℝ)))

def outside (q₀ : Branch H) (J₁ : H.coe.Subgraph) :=
  Reduction.edges H \ (retained H q₀.tree ∪ Reduction.edges (J₁.map H.hom))

include sch slot zeta in
theorem plain (s : Result w B A k i hn hc .plain q₀) (mr : MeasurableSet R)
    (sub : ∀ t ∈ E, project q₀ t ∈ R) (pos : ∀ j, 0 ≤ a₀ j) :
    retainedMass B A w i M (labels hn hc) H a₀ 1 E ≤
      headCost B A (labels hn hc) H a₀ * loss n w.ζ (omitted q₀).card *
        treeMass B A w i M (labels hn hc) q₀ R := by
  apply reduce_cost sch s.sub.2 i mr sub _ pos
  have b := (lemma_chordfactor sch.setup sch.date.le slot s rfl).2
  rw [sch.size] at b
  rw [div_one,zeta]
  exact ENNReal.ofReal_le_ofReal b

include sch slot zeta in
theorem specified (permit : Permit w B A β k hn hc (.specified J₁ ξ opt))
    (s : Result w B A k i hn hc (.specified J₁ ξ opt) q₀) (mr : MeasurableSet R)
    (sub : ∀ t ∈ E, project q₀ t ∈ R) (pos : ∀ j, 0 ≤ a₀ j) :
    retainedMass B A w i M (labels hn hc) H a₀
      (Extraction.massOf B A P.t₁ (labels hn hc) (J₁.map H.hom)) E ≤
    headCost B A (labels hn hc) H a₀ *
      (loss n w.ζ (outside q₀ J₁).card * Restriction.inverse B A q₀ (inside q₀ J₁) hn hc) *
      treeMass B A w i M (labels hn hc) q₀ R := by
  apply reduce_cost sch s.sub.2 i mr sub _ pos
  have b := lemma_cancelA sch.setup sch.date.le slot permit s
  dsimp only at b
  rw [sch.size] at b
  rw [Extraction.massOf,zeta,omitted,←show Reduction.edges (J₁.map H.hom) =
    (Set.toFinite (J₁.map H.hom).edgeSet).toFinset from rfl,b,inverse_eq sch]
  have nn : ∀ j, 0 ≤ sums B A (labels hn hc) P.t₁ j :=
    fun j => (sch.setup.total_pos B A _ ⟨sch.date.le,le_rfl⟩).le
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ => le_min (nn e) (by positivity))]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exterior_le n w.ζ _ nn)) _

end
end CoulombR12.Chords
