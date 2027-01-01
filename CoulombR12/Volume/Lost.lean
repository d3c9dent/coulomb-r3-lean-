import CoulombR12.Volume.Payment
import CoulombR12.Volume.Time
import CoulombR3.Section3.VolumeInvest
import CoulombR3.Section3.VolumeEdges

/-! A prescribed deletion cannot be restored. Any restored bridge is light even for the new enlarged graph weight. -/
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
variable (r₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v t₀ F₀ S₀ P)
    {z₂ : Phases (Ed q) × PhasePoint}

lemma off_mid (h : Ordering.Result w B A k i hn hc m q) {e : Sym2 H.verts}
    (p : e ∈ q.tree.edgeSet) : q.order.π.middle ≠ some e := by
  rw [h.choice]
  cases m with
  | plain => simp [Given]
  | specified J a l =>
    obtain ⟨_,_,_,_,_,_,_,_,_,t,_⟩ := h.info
    cases l with
    | none => simp [Given]
    | some f =>
      intro eq
      have m : embedEdge J f = e := Option.some.inj eq
      exact (t f rfl).2 (m ▸ p)

lemma book_small {I : Finset (Sym2 H.verts)} {l : List (Move H.verts)} {j t : ℕ}
    (pn : 1 ≤ P.N)
    (sub : q.order.forest ≤ q.tree) (ac : q.tree.IsAcyclic) (edge : q.tree.Adj x y)
    (f : Book c.L c.R (Ordering.price w B A k i H q.order.forest hn hc) I j l t)
    (mem : s(x,y) ∈ covered l) :
    Ordering.cost B A H hn hc s(x,y) ≤ P.N ^ Scales.maximum w := by
  obtain ⟨r,_,v,_,mv,_,d₀,_⟩ := Restoration.read_book f f mem
  cases v with
  | weak e' =>
    have eq : s(x,y) = e' := Finset.mem_singleton.mp mv
    subst e'
    have a := (Scales.bounds w i r).1
    have p : -Scales.lo w i r ≤ Scales.maximum w :=
      (neg_nonpos.mpr a.le).trans ((Restore.last_pos w 0).trans (Restore.last_lt w 0)).le
    exact le_trans d₀ (Real.rpow_le_rpow_of_exponent_le pn p)
  | ordinary e' r' =>
    have eq : s(x,y) = e' := Finset.mem_singleton.mp mv
    subst e'
    exact le_trans d₀.1 (Real.rpow_le_rpow_of_exponent_le pn (Scales.greatest w i r))
  | group W =>
    obtain ⟨C,l,sp,_⟩ := d₀ _ mv
    exfalso
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac edge)
    apply around l.loop l.mem
    intro a b t n
    exact Adj.reachable (deleteEdges_adj.mpr ⟨sub (sp _ t n),n⟩)

end
end CoulombR12.Volume
