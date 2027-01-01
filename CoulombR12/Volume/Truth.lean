import CoulombR12.Volume.Project
import CoulombR3.Section3.VolumeDiameter

/-! The root reading has no shear, including for a locked pair. Fixed rows recover the measurements in the two physical histories. -/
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

namespace Realizes
variable (a : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
include a

lemma fits : (scene q i v t₀ F₀ S₀).L.Fits P.t₁ := by
  obtain ⟨s,_,_,r,h⟩ := a.pay
  exact s.tree.fits a.physical_copy.nn (fun i v => (h.anchors r.data i v).2)
    (fun _ _ m => h.times r.data _ (a.span.2.1 (a.span.1 m)))

lemma root_phase (j) (h : q.order.blank.parent j = none) :
    let c := scene q i v t₀ F₀ S₀
    observed P c j = history P (c.L.anchor j) j := by
  intro c
  obtain ⟨s,_,_,r,d⟩ := a.pay
  have p : c.L.parent j = none := h
  have z := (d.anchors r.data _ (s.tree.root_iff.mp p)).1
  have n : min (c.L.clock j) 0 = 0 := min_eq_right ((s.tree.root_time p).symm ▸ z)
  unfold observed
  rw [c.L.root p]
  simp [castPin,n]

end Realizes

variable (a : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    (a' : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ Q)
    (j₀ : history P 0 = fill a₀ z₀) (j₁ : history Q 0 = fill a₀ z₁)
include a a' j₀ j₁

lemma agree (eq : (split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).1 =
    (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).1) :
    ReadSame (scene q i v t₀ F₀ S₀) x P Q := by
  intro j u
  rw [← read_eq j₀ a.physical_copy a.fits,← read_eq j₁ a'.physical_copy a'.fits]
  exact congrFun eq (⟨j,u⟩ : Fixed q x)

end
end CoulombR12.Volume
