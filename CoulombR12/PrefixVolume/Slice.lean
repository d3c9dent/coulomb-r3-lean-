import CoulombR12.PrefixVolume.Diameter

/-! Change variables at fixed tree times and fixed exterior sample, averaging over bridge cells before summing. -/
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

variable {use : Set (Ed q)}
variable {S : Set (Phases H.verts)} {p h : Phases H.verts → ℝ≥0∞}

theorem Geometry.slice (a : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η) (hS : MeasurableSet S) (hp : Measurable p) (hh : Measurable h)
    (live : ∀ z ∈ S, ∃ P : GroupSystem n, history P 0 = fill a₀ z ∧
      Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P ∧
      ∀ y, Raw o r v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P y → p z ≤ h y) :
    (∫⁻ z in S, p z) ≤ price w B Z k b * ∫⁻ y, h y := by
  rcases S.eq_empty_or_nonempty with l|⟨z,hz⟩
  · simp [l]
  obtain ⟨P,_,u,_⟩ := live z hz
  let c := scene q i v t₀ F₀ S₀
  let s := boxScaleP0 n η
  let f := c.L.measure a₀
  have reg : Coordinates.Range.Regular (H:=H) c.L a₀ S := by
    have reg : Coordinates.Range.Regular (H:=H) c.L a₀
        (FixedCoordinates.domain w cal₀ A Λ β d M ε D Z k (buffer w b)
          i q.order (putTimes q v) t₀ F₀ S₀ δ a₀) :=
      a.reg i q.order (putTimes q v) t₀ F₀ S₀ δ a₀
    refine reg.mono ?_
    intro y hy
    obtain ⟨Q,e,v,_⟩ := live y hy
    obtain ⟨_,hn,hc,x,b⟩ := v.pay
    exact ⟨Q,hn,hc,e,x.toPrefix,x.clear,b⟩
  let e := split q x
  let R := fun z l => ∃ Q : GroupSystem n, history Q 0 = fill a₀ z ∧
    Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ Q ∧ cells o r s v Q l ∧
    ∀ y, Raw o r v c s Q y → p z ≤ h y
  have eq := ((preserves q x).symm e).lintegral_comp hh
  rw [← eq]
  refine TreeVolume.kernel (L:=lengthFee w B Z k b) (f:=f) (h:=fun a => h (e.symm a))
    e (preserves q x) hS hp (hh.comp e.symm.measurable) reg.1 reg.2 (a.pos η)
    (r.number u.sound u.span.2.1) R ?_ ?_ ?_
  · intro y hy
    obtain ⟨Q,d,j,h⟩ := live _ hy
    exact ⟨_,Q,d,j,(fun _ => rfl : cells o r s v Q (fun j => TreeVolume.cell s (truth o v Q (r.bridge j)))),h⟩
  · rintro y _ y' _ g l ⟨Q,d,v',f,_⟩ ⟨Q',d',v'',f',_⟩
    exact diameter v' v'' d d' a hη g f f'
  rintro y _ l ⟨Q,d,j,m',pay⟩ z hz
  let z₁ := e.symm ((e (f y)).1,z)
  have back : e z₁ = ((e (f y)).1,z) := e.apply_symm_apply _
  apply pay z₁
  constructor
  · intro i u
    have eq₀ : z₁ i = f y i :=
      congrFun (congrArg Prod.fst back) (⟨i,u⟩ : Fixed q x)
    exact eq₀.trans (read_eq d j.physical_copy j.fits i)
  intro u
  have eq₀ : z₁ u.val = z u := congrFun (congrArg Prod.snd back) u
  exact (congrArg (TreeVolume.cell s) eq₀).trans ((hz u).trans (m' u).symm)

end
end CoulombR12.PrefixVolume
