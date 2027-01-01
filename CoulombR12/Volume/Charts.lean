import CoulombR12.Volume.Orient
import CoulombR12.Restore.Theorem

/-! One set of chart estimates valid for every admitted pair of histories and every tree-time slice. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Volume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open Coordinates.Range (Scene Order Branch Mode)
variable {n k b i j : ℕ} {α σ D Z d M K₀ ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {δ : Bool}
    {F₀ : Set (Sym2 (Fin n))} {S₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData α σ} {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration F.base} {q : Branch H} {m : Mode H}
    {x y z : H.verts} {η s C : ℝ}
open TreeVolume (Ed Times label project putTimes put_eq put_out put_back on_paths changeSet
  change_off change_tracks buffer scene)
variable {v : Times q}
open Restoration (ReadSame read_eq observed Close castPin)
open TreeVolume (Orientation Rows Extra Fixed Cell split cells neighbouring truth preserves
  measurements firm cell)
variable {o : Orientation q} {r : Rows q x}
    {z₀ z₁ : Phases H.verts} {a₀ : State n} {l : Extra q x → Cell}
open TreeVolume (Raw Fits Related align clocks adjust lost decode cast_zero datum decode_preserves rows)
variable {use : Set (Ed q)}

def lengthFee (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) :=
  Restore.finalCost w B Z k (buffer w b) (4*2) 0

def price (w : Coordinates.Range) (B : VlasovBackground) (Z : ℝ) (k b : ℕ) :=
  2*TreeVolume.cubeFee (2*w.g) (lengthFee w B Z k b)

structure Charts (F : FlowData α σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z : ℝ) (k b n : ℕ) : Prop where
  large : 3 ≤ n
  reg : Response.CoordinatesOK F w cal₀ A Λ β d M ε D Z k (buffer w b) n
  restore : Restore.Restored F w cal₀ A Λ β d M ε D Z k (buffer w b) n

theorem Charts.pos (u : Charts F w cal₀ A Λ β d M ε D Z k b n) (η : ℝ) :
    0 < boxScaleP0 n η :=
  boxScaleP0_pos (by exact_mod_cast (show 0 < n from (by have := u.large; omega)))

theorem charts (F : FlowData α σ) (cal : Calibration F.base)
    (p : Scales.Tiny w ε) (delta : w.δ' ≤ w.p.deltaStar) (tiny : w.γ < Scales.maximum w) :
    ∀ᶠ Z : ℝ in atTop, ∀ D : ℝ, 0 < D → D ≤ 1 → ∀ k b : ℕ,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ A : Graph.Settings, ExteriorBounds.Regime w cal A → A.A ≤ a₀ →
    ∀ {Λ : Finset ℝ} {d M : ℝ}, Dates.Slots w Λ d → 1 ≤ M →
    ∀ᶠ n : ℕ in atTop, Graph.Terminal w D Z n → ∀ β : ℝ,
      Charts F w cal A Λ β d M ε D Z k b n := by
  filter_upwards [Response.proposition_coordinates F cal p delta,
    Restore.proposition_restore F cal p delta tiny] with Z reg restore D dp du k b
  obtain ⟨a,v,g⟩ := reg D dp du k (buffer w b)
  refine ⟨a,v,?_⟩
  intro A h c Λ d M s hm
  filter_upwards [eventually_ge_atTop 3,g A h c s hm,restore D dp k (buffer w b) A h s hm]
    with n hn l r t β
  exact ⟨hn,l t β,r t β⟩

end
end CoulombR12.Volume
