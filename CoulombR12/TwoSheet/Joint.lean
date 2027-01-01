import CoulombR12.TwoSheet.Deck

/-! Joint restrictions of the integral, with a single projection for the phases and all dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.TwoSheet
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 SimpleGraph Section2.Sync
open Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open TreeVolume Restoration PinMoment
open TwoChords
open TwoChords.Paper (Slots clocks realPhase deposit)
open TwoChords.Residence (thick)
open TwoFee
open TwoIntegral (History Scales Supported)
open CoulombR12.Tree (μ₀ μ₁)
open scoped Interval ContDiff
set_option linter.unusedSectionVars false
variable {n k : ℕ} {a σ E H d μ M Q R δ t : ℝ}
    {F : FlowData a σ} {w : Coordinates.Range} {A : Graph.Settings}
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]
    {G B D : SimpleGraph V} {x y : V} {e : Sym2 V} {i : I}
    {u : V → Fin n} {L : V → ℝ → PhasePoint}
    {p : I → RoughPin} {φ : Fin 2 → ℝ} {h : History F w A n μ}

open ShortRank
open TwoIntegral (Integrand)
abbrev Joint (V : Type) := (V → PhasePoint) × (Sym2 V → ℝ)
variable {Ω : Type} [MeasurableSpace Ω] {Z : Ω → V → PhasePoint} {θ : Ω → Sym2 V → ℝ}
    {Y : Ω → V → ℝ → PhasePoint}
    {b : Scales V E} {J : V → PhasePoint} {τ : Sym2 V → ℝ}
    {Y₀ : (V → PhasePoint) → V → ℝ → PhasePoint} {U : Set (Joint V)}

lemma product_m (mb : ShortRank.Model.Family Y) (mt : Measurable θ) :
    Measurable (fun x => b.product B (Y x) (θ x)) := by
  apply Finset.measurable_prod
  intro e _
  have t := (measurable_pi_apply e).comp mt
  induction e using Sym2.inductionOn with
  | mk i j =>
    exact Measurable.ite
      ((measurableSet_le ((mb.eval t i).fst.sub (mb.eval t j).fst).norm measurable_const).inter
        (measurableSet_le ((mb.eval t i).snd.sub (mb.eval t j).snd).norm measurable_const))
      measurable_const measurable_const

def cell (b : Scales V E) (B : SimpleGraph V)
    (Y₀ : (V → PhasePoint) → V → ℝ → PhasePoint) (U : Set (Joint V)) :
    Integrand V := fun J τ => if (J,τ) ∈ U then b.product B (Y₀ J) τ else 0

lemma cell_m (m : ShortRank.Model.Family Y₀) (u : MeasurableSet U) :
    Measurable (uncurry (cell b B Y₀ U)) :=
  Measurable.ite u (product_m (m.comp measurable_fst) measurable_snd) measurable_const

lemma cell_on (u : (J,τ) ∈ U) : cell b B Y₀ U J τ = b.product B (Y₀ J) τ :=
  ite_eq_left u

lemma cell_mem (m : cell b B Y₀ U J τ ≠ 0) : (J,τ) ∈ U := by
  by_contra h
  exact m (ite_eq_right h)

/-- Projection is applied to the entire tuple; a product of projections of
individual tests would lose the shared stop. -/
lemma projected {Λ : Type} [TopologicalSpace Λ] {K : Set Λ} (l : IsCompact K)
    {π : Λ → Joint V} (m : ContinuousOn π K) {P : Joint V → Prop}
    (h : ∀ z ∈ K, P (π z)) :
    IsCompact (π '' K) ∧ ∀ z ∈ π '' K, P z :=
  ⟨l.image_of_continuousOn m,by rintro _ ⟨z,q,rfl⟩;exact h _ q⟩

end
end CoulombR12.TwoSheet
