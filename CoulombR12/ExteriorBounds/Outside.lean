import CoulombR12.ExteriorBounds.Histories
import CoulombR12.Insertion.Global

/-! The exterior estimate from selected stopped histories, uniformly after choosing the support cutoff and before fixing the graph strength. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExteriorBounds
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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
open Centres (Side Allow l rgt uniformC)
variable {hc : P.cls = fun _ => 0} {i j₀ : Fin n} {q : Sym2 (Fin n)}
    {e₁ e₂ : LocalEdge P}
variable {I : Full n}
open Centres (Model bill adj adj_nn allowance portion)

open CycleMix (Active History)


attribute [local irreducible] Sync.size
variable {R : Rules (Fin n)} {m k : ℕ}

theorem outside (F : FlowData a σ) (cal : Calibration F.base) (p : Scales.Tiny w ε)
    (delta : w.δ' ≤ w.p.deltaStar) :
    ∀ᶠ Z : ℝ in atTop, ∀ D₀ : ℝ, 0 < D₀ → D₀ ≤ 1 →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Settings, Regime w cal A → A.A ≤ a₀ →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D₀ Z n → ∀ β : ℝ,
      Response.OutsideEstimate F w cal A Λ β d M ε D₀ Z n := by
  obtain ⟨C,k⟩ := Centres.secant F.base w
  filter_upwards [ExteriorBounds.summable p cal (zero_lt_one.trans_le k.one),
    Pruning.small_trees w (Lag.length w),Insertion.all_settings w p.1] with Z m t b D₀ dp du
  obtain ⟨a₀,ap,r⟩ := m D₀ dp du
  refine ⟨a₀,ap,?_⟩
  intro A h low Λ d M sl hm
  filter_upwards [r A.A A.ap low,t D₀ dp,b D₀ dp,recorded F cal h delta sl hm ε D₀ Z,
    eventually_thresh cal w A,Centres.eventually_price cal A,
    Centres.eventually_allow cal p h.shrink,
    Centres.eventually_groups F w cal A Λ D₀ Z delta h.bar h.tol h.narrow h.gamma]
    with n ar tree bd reg q pr g l term β P Q T H x y f i
  rw [←h.inheritZ] at ar
  have z := h.spread p
  have ly := Centres.side p h.fine (bd A z) (l term) y
  have lx := Centres.side p h.fine (bd A z) (l term) x
  have r : Pair T cal w A H Λ d M ε C :=
    ⟨lx,ly,i,f,pr,k,g,matching x.data h.tol q h.narrow (single x)⟩
  have a : Input T cal w A H Λ d M ε C := ⟨r,reg term tree x,reg term tree y,z.le⟩
  exact ⟨_,rfl,a.exterior p ar x.chosen y.chosen⟩


end
end CoulombR12.ExteriorBounds
