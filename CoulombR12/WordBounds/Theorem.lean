import CoulombR12.WordBounds.Both
import CoulombR12.WordBounds.Shape

/-! Summing exterior walks with constants in the order required by the path estimates. -/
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
open Moments (clock spread spread_pos)
variable {C₁ x y : ℝ} {g : ℕ}

/-- Lemma l:walkintegral and equation eq:wordbound. Both the calibration
and the exponential base C are chosen before the settings A, which include
the bulk amplitude A.A. The time horizon occurs in the explicit prefactor
and in walkLn. Both orientations obey the very same bound. -/
theorem lemma_walkintegral (B : VlasovBackground) (w : Coordinates.Range) :
    ∃ D : Calibration B, D.Supply.{0} w.β ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (A : Settings), Regime w D A → ∀ ε : ℝ, Scales.Tiny w ε →
    ∀ Λ : Finset ℝ, (∀ ν ∈ Λ, 0 < ν) → w.p.nu ∈ Λ → ∀ C₁ : ℝ, 0 < C₁ →
    ∀ x y : ℝ, 0 < x → x < y → y < w.p.lam/10 → ∀ g : ℕ,
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → ∀ᶠ n : ℕ in atTop,
    ∀ {P Q : GroupSystem n} {T : Twin P Q} {H : Full n},
      Histories T D w A H Λ C₁ D₀ Z x y ε g →
      ∀ I : Full n, (∀ e ∈ I.edgeSet, outer H e) →
        I.Connected → (Set.toFinite I.edgeSet).toFinset.Nonempty →
        graphNullity I.spanningCoe ≤ w.R →
        ∀ c : ℝ, c ≤ 1 → (I.edgeSet.ncard:ℝ) ≤ 200*c*Real.log n →
        ∀ M m : ℕ, Both T B w A C (Sync.size g y) I M m := by
  obtain ⟨D,supply⟩ := Calibration.exists_uniform.{0} B w.β
  obtain ⟨C,sec⟩ := Centres.secant B w
  have cp := zero_lt_one.trans_le sec.one
  refine ⟨D,supply,base D C,by unfold ExteriorBounds.base; positivity,?_⟩
  intro A reg ε tiny Λ pp mem C₁ hp x y xp xy yp g
  filter_upwards [comparison supply sec reg tiny pp mem hp xp xy yp g] with Z z D₀ pos
  filter_upwards [z _ pos,largeN B w A cp (Sync.size g y)] with
    n facts price P Q T H pair I ext con ne rank c le sz M m
  obtain ⟨_,q⟩ := facts pair
  exact q.both price ext con ne rank (size_bound T.size le sz) M m

end
end CoulombR12.WordBounds
