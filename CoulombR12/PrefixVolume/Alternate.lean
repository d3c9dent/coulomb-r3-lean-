import CoulombR12.PrefixVolume.Restriction
import CoulombR12.PrefixVolume.Supplement

/-! A full charge bound after moving one time, without presupposing that the edge is ordinary. -/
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
open TreeVolume (Config pack pack_measurable chargePins charged integrate density_pi measurable_tensor)
variable {u : Times q → H.verts → ℝ}
    {R : Set (State n × Times q)} {f : State n × Times q → ℝ≥0∞}
    {g : Config (Ed q) → ℝ≥0∞} {ρ : Ed q → RoughPin → ℝ≥0∞} {K : ℝ≥0∞}
    {τ : State n → ℝ} {μ₀ : Ed q → Measure ℝ}
variable {Ω : State n → Ed q → Measure ℝ} {p : Ed q → State n × ℝ → ℝ≥0∞}
open TreeVolume (Ranges spanR infR boundsR embed_pair pre rate pre_cast rate_sub
  mark_of_ranges free bridge surcharge charge expense charges cell_near)
open Restoration (deleted_bill)
open Coordinates.Range (Given)
open CoulombR3.Section4.Marginal (trial)
variable (r₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

lemma Accepted.one_more (j : Ed q) (U : Set ℝ) (off : ¬tagged F₀ q j)
    (live : Accepted w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R f g) :
    payment B (induced A τ o j U Ω) R f ≤
      ENNReal.ofReal (A.A*Real.log n) * payment B Ω R f := by
  apply marginal (i:=i) (w:=w) (Λ:=Λ) (M:=M) (d:=d) (cal:=cal₀)
  intro y v t
  obtain ⟨P,hn,hc,rfl,atStop,r,_,ev,_⟩ := live y v t
  obtain ⟨_,_,_,h,_⟩ := r.pay
  exact ⟨P,hn,hc,rfl,atStop,r.physical_copy,h.data,mt (r.tags hn hc j).mpr off,ev⟩

variable {W₀ : Set (Config (Ed q))}

/-- The changed time is allowed anywhere in the whole physical
domain. Neither the mark exclusion nor the angular exclusion is an
assumption. The unsynchronized condition concerns the single moved pin. -/
def Alternate (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z η : ℝ) (k b i : ℕ) (q : Branch H)
    (m : Mode H) (δ : Bool) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (u : Times q → H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (L : Shell q) (τ : State n → ℝ) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (W₀ : Set (Config (Ed q))) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) (j : Ed q) :=
  ∀ y v, (y,v) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0)
    (t : Pins.Times n),
    history P 0 = y ∧ τ y = P.t₁ ∧ Prefix w cal A Λ β ε D Z i H hn hc ∧
    ExteriorResponse.Untriggered w B A (labels hn hc) ∧ Ordering.Result w B A k i hn hc m q ∧
    update (project q t) j (v j) = v ∧
    Measurements w cal A M d Z k b i hn hc q.order t (u v) F₀ S₀ δ ∧
    Moments.Minor w A (edge H hn hc j.val) ∧ v j ∈ Dates.domain A (edge H hn hc j.val) ∧
    Fits o use v (scene q i v (u v) F₀ S₀) ∧ Actual B A w i M q Ω hn hc ∧ OnShell L F₀ hn hc ∧
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (boxScaleP0 n η) P z →
      pack v z ∈ W₀ ∧ weak B A q F₀ hn hc * f (y,v) ≤ g (pack v z)

theorem Alternate.accept (j : Ed q) (keep : j.val ∈ q.order.forest.edgeSet)
    (np : j.val ∉ q.order.R.edgeSet) (no : label q j ∉ q.order.paths)
    (h : Alternate w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R W₀ f g j)
    (a : Geometry w cal₀ A Λ β d M ε D Z k (b+1) n)
    (flex : Flexible w cal₀ A Λ d M n) :
    Accepted w cal₀ A Λ β d M ε D Z η k (b+1) i q m δ o x use u F₀ S₀ L τ Ω R
      (R.indicator f) (W₀.indicator g) ∧ (R.Nonempty → ¬tagged F₀ q j) := by
  have step (y v) (hv : (y,v) ∈ R) :
      ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
        history P 0 = y ∧ τ y = P.t₁ ∧
        Presented w cal₀ A Λ β d M ε D Z k (b+1) i q m δ v (u v) F₀ S₀ P ∧
        Fits o use v (scene q i v (u v) F₀ S₀) ∧ Actual B A w i M q Ω hn hc ∧
        OnShell L F₀ hn hc ∧ ¬tagged F₀ q j ∧
        ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (boxScaleP0 n η) P z →
          weak B A q F₀ hn hc * R.indicator f (y,v) ≤ W₀.indicator g (pack v z) := by
    obtain ⟨P,hn,hc,t,ini,stop,pr,c,ord,eq,draw,small,ht,fit,ev,sh,maj⟩ := h y v hv
    have r : Prepared w cal₀ A Λ β d M ε D Z i H hn hc := ⟨pr,a.read pr.input.prior⟩
    have u₁ : Presented w cal₀ A Λ β d M ε D Z k b i q m δ (project q t) (u v) F₀ S₀ P :=
      ⟨hn,hc,t,⟨r,c⟩,ord,rfl,draw.record r a.bound.data⟩
    obtain ⟨p,off,_⟩ := u₁.retime flex j keep np no small ht
    rw [eq] at p
    refine ⟨P,hn,hc,ini,stop,p,fit,ev,sh,mt (p.tags hn hc j).mp off,?_⟩
    intro z rel
    obtain ⟨hw,upper⟩ := maj z rel
    rw [indicator_of_mem hv,indicator_of_mem hw]
    exact upper
  constructor
  · intro y v hv
    obtain ⟨P,hn,hc,t,d,p,l,r,f,_,e⟩ := step y v hv
    exact ⟨P,hn,hc,t,d,p,l,r,f,e⟩
  rintro ⟨⟨y,v⟩,hv⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,off,_⟩ := step y v hv
  exact off

end
end CoulombR12.PrefixVolume
