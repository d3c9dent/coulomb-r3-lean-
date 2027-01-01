import CoulombR12.Volume.Slice

/-! Restore the tree orientation using a volume preserving signed shear. -/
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

variable {S : Set (Phases H.verts)} {p : Phases H.verts → ℝ≥0∞}
    {g : Phases (Ed q) × PhasePoint → ℝ≥0∞}

/-- Fixed exterior and fixed assigned tree times, already in child-minus-parent
coordinates. The two histories used for comparison may have different omitted
times. -/
theorem Charts.oriented (a : Charts F w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η) (hS : MeasurableSet S) (hp : Measurable p) (hg : Measurable g)
    (root : q.order.z x = x)
    (live : ∀ z ∈ S, ∃ P : GroupSystem n, history P 0 = fill a₀ z ∧
      Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P ∧
      Fits o use v (scene q i v t₀ F₀ S₀) ∧
      ∀ y, Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P y → p z ≤ g y) :
    (∫⁻ z in S, p z) ≤ price w F.base Z k b * ∫⁻ y, g y ∂(volume.prod volume) := by
  rcases S.eq_empty_or_nonempty with l|⟨z,hz⟩
  · simp [l]
  obtain ⟨_,_,u,_⟩ := live z hz
  obtain ⟨r⟩ := rows u.sound u.span.1 u.span.2.2 root
  have h := decode_preserves o r use v
  rw [← h.lintegral_comp hg]
  refine a.slice (q:=q) (m:=m) (δ:=δ) (i:=i) (o:=o) (r:=r) (t₀:=t₀) (v:=v) (a₀:=a₀)
    (F₀:=F₀) (S₀:=S₀) hη hS hp (hg.comp h.measurable) ?_
  intro y hy
  obtain ⟨P,d,a,f,b⟩ := live y hy
  exact ⟨P,d,a,fun _ e => b _ (related e a f)⟩

end
end CoulombR12.Volume
