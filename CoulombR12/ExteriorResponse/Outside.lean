import CoulombR12.ExteriorResponse.Prefixes
import CoulombR12.ExteriorResponse.Supports

/-! Exterior response and return on arbitrary selected prefixes under the standing local conditions and the first cycle test. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ExteriorResponse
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
variable {C₁ : ℝ} {g : ℕ}
open WordBounds

lemma initial_test (w : Coordinates.Range) : Lag.hi w < w.p.lam/10 := by
  have h : Lag.hi w ≤ w.p.nu/10^8 := Scales.first_upper w 0 0
  linarith [w.p.hnu_lt,w.p.hlam_pos]

/-- Proposition p:outside. The three conclusions in Exterior.Outside are
the nonnegative solution with its uniqueness and both bounds, the same
bounds for absolute matrix iteration and the bounds for matrix solutions.
The two selections may use unrelated witnessing stamps. -/
theorem proposition_outside (supply : D.Supply.{0} w.β) (p : Scales.Tiny w ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → D₀ ≤ 1 →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Settings, Regime w D A → A.A ≤ a₀ →
    ∀ Λ : Finset ℝ, (∀ ν ∈ Λ, 0 < ν) → w.p.nu ∈ Λ → ∀ C₁ : ℝ, 0 < C₁ →
    ∀ᶠ n : ℕ in atTop, ∀ {P Q : GroupSystem n} {T : Twin P Q} {H : Full n},
    Compared T D w A H Λ C₁ ε D₀ Z → Pruning.IsSingle B A P →
    Untriggered w B A (l T) → Untriggered w B A (rgt T) →
    Outside (rules T w B A H D₀) T.kE (duration P Q) n w.α w.σ := by
  obtain ⟨C,k⟩ := Centres.secant B w
  filter_upwards [ExteriorBounds.summable p D (zero_lt_one.trans_le k.one),
    Pruning.small_trees w (Lag.length w),Insertion.all_settings w p.1] with Z m t b D₀ dp du
  obtain ⟨a₀,ap,r⟩ := m D₀ dp du
  refine ⟨a₀,ap,?_⟩
  intro A h low Λ pp mem C₁ cp
  obtain ⟨M,prep⟩ := (witness supply h pp mem cp (half_pos w.p.hnu_pos)
    (half_lt_self w.p.hnu_pos) (Lag.apart w).1 (Lag.apart w).2.1 (initial_test w) w.g).exists
  filter_upwards [r A.A A.ap low,t D₀ dp,b D₀ dp,prep,
    eventually_thresh D w A,Centres.eventually_price D A,Centres.eventually_allow D p h.shrink]
    with n ar tree bd make q pr g P Q T H s one tl tr
  rw [←h.inheritZ] at ar
  have z := h.spread p
  have a := make tree (s.left.conditions tl)
  have u := make tree (s.right.conditions tr)
  have lx := s.left.side p h.fine (bd A z) a.history.data
  have ly := s.right.side p h.fine (bd A z) u.history.data
  have match' := ExteriorBounds.matching a.history.data h.tol q h.narrow one
  have v : Two T D w A H Λ (w.p.nu/2) M ε C (Lag.length w) :=
    ⟨⟨entry lx p h.fine,entry ly p h.fine,s.outside,pr,k,g,match'⟩,a,u,z.le⟩
  exact exterior v (flags_eq s lx ly) p ar s.left.chosen s.right.chosen

end
end CoulombR12.ExteriorResponse
