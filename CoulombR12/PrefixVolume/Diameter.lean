import CoulombR12.PrefixVolume.Geometry

/-! Uniform diameter of the surplus absolute measurements on one list of half-open bridge cells. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PrefixVolume
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open scoped Interval RealInnerProductSpace
open Volume
open FixedCoordinates (Prepared Prefix Measurements)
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
    {t₀ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
variable {cal₀ : Calibration B} {q : Branch H} {m : Mode H}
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
set_option maxRecDepth 4096

namespace Presented
variable (a : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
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

end Presented

variable (a : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    (a' : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ Q)
    (j₀ : history P 0 = fill a₀ z₀) (j₁ : history Q 0 = fill a₀ z₁)
include a a' j₀ j₁

lemma agree (eq : (split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).1 =
    (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).1) :
    ReadSame (scene q i v t₀ F₀ S₀) x P Q := by
  intro j u
  rw [← read_eq j₀ a.physical_copy a.fits,← read_eq j₁ a'.physical_copy a'.fits]
  exact congrFun eq (⟨j,u⟩ : Fixed q x)

variable {use : Set (Ed q)}

lemma diameter (u : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η)
    (eq : (split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).1 =
      (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).1)
    (p : cells o r (boxScaleP0 n η) v P l) (p' : cells o r (boxScaleP0 n η) v Q l) :
    ‖(split q x (measurements q i v t₀ F₀ S₀ a₀ z₀)).2 -
      (split q x (measurements q i v t₀ F₀ S₀ a₀ z₁)).2‖ ≤ lengthFee w B Z k b * boxScaleP0 n η := by
  let c := scene q i v t₀ F₀ S₀
  have read := agree a a' j₀ j₁ eq
  obtain ⟨s,hn,hc,d₁,c₁⟩ := a.pay
  obtain ⟨_,_,hc',d₂,c₂⟩ := a'.pay
  have anchor (j : H.verts) : c.L.anchor j ∈ common P Q :=
    ⟨le_max_right ..,le_min (a.fits j) (a'.fits j)⟩
  have h : Close P Q q.tree c (2*boxScaleP0 n η) := neighbouring a.sound (u.pos η) p p'
  have k₀ := (BridgeEstimates.compare_all u.bound d₁.toPrepared d₂.toPrepared c₁ c₂ u.hm u.small hη (by norm_num : (0:ℝ) ≤ 2) a.span.2.1
    a.span.2.2.connected (s.tree.root_iff.mp r.start) read h).1
  apply (pi_norm_le_iff_of_nonneg ((Restoration.phase_nn P Q x _).trans (k₀ x _ (anchor x)))).mpr
  intro j
  have rt : q.order.blank.parent j = none := not_not.mp (not_or.mp j.property).2
  change ‖c.L.measure a₀ z₀ j.val - c.L.measure a₀ z₁ j.val‖ ≤ _
  rw [read_eq j₀ a.physical_copy a.fits,read_eq j₁ a'.physical_copy a'.fits,
    a.root_phase _ rt,a'.root_phase _ rt,Prod.norm_def]
  exact max_le ((k₀ j.val).x (anchor _))
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (k₀ j.val _ (anchor j.val)))

end
end CoulombR12.PrefixVolume
