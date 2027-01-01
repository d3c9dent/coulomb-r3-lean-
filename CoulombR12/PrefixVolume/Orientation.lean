import CoulombR12.PrefixVolume.Slice

/-! Free orientations and shears, with the physical histories and all box representatives kept in the pointwise hypothesis. -/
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

lemma related (z : Raw o r v (scene q i v t₀ F₀ S₀) s P z₀)
    (a : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    (fit : Fits o use v (scene q i v t₀ F₀ S₀)) :
    Related o x use v (scene q i v t₀ F₀ S₀) s P (decode o r use v z₀) := by
  let c := scene q i v t₀ F₀ S₀
  constructor
  · exact (z.equal x (.inl rfl)).trans (a.root_phase x r.start)
  · intro e he
    have cl := clocks a.sound o r e he a.pay.1
    have eq := align a.sound o r e he z
    change adjust o r use v e (z₀ (r.row e)) = _
    simp only [adjust,ite_eq_right (show ¬lost q e from not_not.mpr he),eq]
    unfold datum
    by_cases h : e.val ∈ q.order.R.edgeSet
    · rw [ite_eq_left h] at cl
      have pos : 0 ≤ c.L.anchor (o.child e) := le_max_right ..
      have same : c.L.anchor (r.row e) = c.L.anchor (o.child e) := by
        unfold Layout.anchor
        change c.L.clock (r.row e) = c.L.anchor (o.child e) at cl
        rw [cl,max_eq_left pos]; rfl
      rw [cl,cast_zero _ pos,same]
      by_cases u : e ∈ use
      · simp only [c,u,h,↓reduceIte,not_true_eq_false,true_and,fit _ u h]
        rfl
      simp [u,h,c]
    rw [ite_eq_right h] at cl
    simp only [h,false_and,↓reduceIte,Layout.anchor,cl]
    rfl
  intro e h
  obtain ⟨j,rfl⟩ := r.surj a.sound e h
  change cell s (adjust o r use v (r.bridge j) (z₀ (r.row _))) = _
  rw [adjust,ite_eq_left h,r.at_bridge]
  exact z.apart j

variable {S : Set (Phases H.verts)} {p : Phases H.verts → ℝ≥0∞}
    {g : Phases (Ed q) × PhasePoint → ℝ≥0∞}

/-- Fixed exterior and fixed assigned tree times, already in child-minus-parent
coordinates. The two histories used for comparison may have different omitted
times. -/
theorem Geometry.oriented (a : Geometry w cal₀ A Λ β d M ε D Z k b n)
    (hη : Scales.maximum w ≤ η) (hS : MeasurableSet S) (hp : Measurable p) (hg : Measurable g)
    (root : q.order.z x = x)
    (live : ∀ z ∈ S, ∃ P : GroupSystem n, history P 0 = fill a₀ z ∧
      Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P ∧
      Fits o use v (scene q i v t₀ F₀ S₀) ∧
      ∀ y, Related o x use v (scene q i v t₀ F₀ S₀) (boxScaleP0 n η) P y → p z ≤ g y) :
    (∫⁻ z in S, p z) ≤ price w B Z k b * ∫⁻ y, g y ∂(volume.prod volume) := by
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
end CoulombR12.PrefixVolume
