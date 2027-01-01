import CoulombR12.Volume.Dominate
import CoulombR12.Volume.Cost
import CoulombR12.Volume.Multiplier

/-! An admissible history need not be chosen measurably. Only the restriction and the test are Borel. -/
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
variable {L : Shell q} {j₀ : Ed q} {W : Ed q → State n → ℝ}

def weak (B : VlasovBackground) (A : Graph.Settings) (q : Branch H)
    (F₀ : Set (Sym2 (Fin n))) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∏ j : Ed q with ¬tagged F₀ q j,
    ENNReal.ofReal (Graph.ratio B A (edge H hn hc j.val) P.t₁)

/-- Every history in the restriction has an admissible extension of its tree times.
The proposed majorant must work for all representatives of the bridge boxes. -/
def Admitted (F : FlowData α σ) (w : Coordinates.Range) (cal₀ : Calibration F.base)
    (A : Graph.Settings) (Λ : Finset ℝ) (β d M ε D Z η : ℝ) (k b i : ℕ) (q : Branch H)
    (m : Mode H) (δ : Bool) (o : Orientation q) (x : H.verts) (use : Set (Ed q))
    (u : Times q → H.verts → ℝ) (F₀ : Set (Sym2 (Fin n))) (S₀ : Set (Sym2 H.verts))
    (L : Shell q) (τ : State n → ℝ) (Ω : State n → Ed q → Measure ℝ)
    (R : Set (State n × Times q)) (f : State n × Times q → ℝ≥0∞)
    (g : Config (Ed q) → ℝ≥0∞) :=
  ∀ y v, (y,v) ∈ R → ∃ (P : GroupSystem n) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0),
    history P 0 = y ∧ τ y = P.t₁ ∧
    Realizes F w cal₀ A Λ β d M ε D Z k b i q m δ v (u v) F₀ S₀ P ∧
    Fits o use v (scene q i v (u v) F₀ S₀) ∧
    Actual F.base A w i M q Ω hn hc ∧ OnShell L F₀ hn hc ∧
    ∀ z, Related o x use v (scene q i v (u v) F₀ S₀) (boxScaleP0 n η) P z →
      weak F.base A q F₀ hn hc * f (y,v) ≤ g (pack v z)

variable (live : Admitted F w cal₀ A Λ β d M ε D Z η k b i q m δ o x use u F₀ S₀ L τ Ω R f g)

include live in
lemma Admitted.project (sl : Dates.Slots w Λ d) (pn : 0 < (n:ℝ))
    (mt : Measurable τ) (mr : MeasurableSet R) (mp : Measurable f) :
    ∃ a : State n → ℝ≥0∞, Measurable a ∧ a ≤ weakFactor F.base A τ o Ω F₀ ∧
    payment F.base Ω R f ≤ total F.base (clock q) R
      (fun z => a z.1 * weighed (ask cal₀ A τ o L F₀) f z) := by
  have h : payment F.base Ω R f ≤ total F.base (clock q) R
      (weighed (bill cal₀ A τ o Ω L F₀) f) := by
    apply pay_le _ (bill_meas pn cal₀ A mt o Ω L F₀) (bill_fin cal₀ A τ o Ω L F₀) mr mp
    intro y v h
    obtain ⟨P,hn,hc,rfl,t,r,_,ev,sh,_⟩ := live y v h
    exact r.dominates sl t o ev sh
  rw [split_bill] at h
  obtain ⟨a,ma,le,eq⟩ := reduced F.base (μ₀:=clock q) (weak_lb F.base A τ o Ω F₀) mr
    (weighed_meas (ask_meas pn cal₀ A mt o L F₀) mp)
  exact ⟨a,ma,le,h.trans eq⟩

end
end CoulombR12.Volume
