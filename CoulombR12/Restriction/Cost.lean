import CoulombR12.Restriction.Project

/-! The actual payment against a Borel image carrying no extra hypotheses on the time laws. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restriction
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph (edgeSet_mono)
open Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

variable {η v C Y s : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restore (Duo Light keeps expense Side Route Uniform Small)
variable {V : Set H.verts} {J₀ : SimpleGraph H.verts} {q₁ X U₀ P₀ C₀ : ℝ}
    {e : LocalEdge P}

variable {G : SimpleGraph H.verts} {root parent son : H.verts} {W : Set H.verts}

variable {tags : Set (Sym2 H.verts)}

open TreeVolume (Ed Times putTimes put_eq put_out scene label buffer Orientation Away
  Related datum truth lost Fits cast_zero cell_near point)
open Volume (Realizes tagged paired)
open Restoration (castPin)
variable {v₁ v₂ : Times q₀} {t₀ : H.verts → ℝ} {y₁ y₂ : Phases (Ed q₀) × PhasePoint}
    {α : Orientation q₀} {use : Set (Ed q₀)} {j₁ : Ed q₀} {p : Scales.Tiny w ε}
open Successive (Budget cost Comparison Proper Moved)
open Returns (growth growth_pos growth_one)
open Measured (Ready Live saving)
open Successive (rank Exterior list low)
attribute [local irreducible] Density.move
variable {P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}


open FirstEquality (picture snap watch code picture_meas code_meas)
open TreeVolume (Config pack Cell)
open Volume (payment Admitted weak weakFactor)
variable {u : Times q₀ → H.verts → ℝ} {R R' : Set (State n × Times q₀)}
    {f : State n × Times q₀ → ℝ≥0∞} {g : Config (Ed q₀) → ℝ≥0∞}
    {τ : State n → ℝ} {Ω : State n → Ed q₀ → Measure ℝ} {y₀ : State n}
    {S : Finset (Ed q₀)} {J₂ : SimpleGraph H.verts}

open Measured (Data times points Band)
open scoped CoulombR12.Volume
open Volume (iid total clock)
variable {ask : GroupSystem n → Times q₀ → Prop} {c₁ : State n → ℝ≥0∞}
variable (src : Source F w cal₀ A Λ β d M ε D Z k b i J₁ q₀ m o u U Y₀ α use L τ Ω R ask)
    (env : Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g)
open TreeVolume (chargePins charges integrate)
open Volume (laws bridgeCost tariff tariff_fin tariff_meas weighed weighed_meas ask_meas)

def factor (F : FlowData a σ) (w : Coordinates.Range) (A : Graph.Settings)
    (Z v : ℝ) (k b : ℕ) (q : Branch H) :=
  Volume.cap F.base ^ Fintype.card H.verts * Volume.price w F.base Z k b *
    TreeVolume.expense q (bridgeCost w F.base A n v)

include src in
theorem Source.volume (ch : Volume.Charts F w cal₀ A Λ β d M ε D Z k b n)
    (lo : Scales.maximum w ≤ v) (hu : v ≤ 1/18) (sl : Dates.Slots w Λ d)
    (bound : Volume.Bounded F w cal₀ A Λ d M ε D Z n) (tr : Volume.TraceOK w F.base A n)
    (mt : Measurable τ) (mu : Measurable u) (mr : MeasurableSet R) (mf : Measurable f)
    (home : q₀.order.z root = root) :
    ∃ g, Measurable g ∧
      Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g ∧
      payment F.base Ω R f ≤ factor F w A Z v k b q₀ * integrate (laws w cal₀ A v L U) g := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := ch.large; omega)
  obtain ⟨c,mc,le,h⟩ := (src.trivial root v f).project sl pn mt mr mf
  obtain ⟨R',g,mr',sub,mg,ae,e,upper⟩ := src.project root v pn mu mr mf mc le
  refine ⟨g,mg,e,h.trans ?_⟩
  rw [total_congr ae sub,factor,mul_assoc (_ * _)]
  refine ch.bundle (i:=i) (m:=m) (δ:=o) (o:=α) (use:=use) (u:=u) (F₀:=U) (S₀:=Y₀)
    lo mr' ((mc.comp measurable_fst).mul (weighed_meas (ask_meas pn cal₀ A mt α L U) mf))
    mg home (clock q₀) (tariff_meas w cal₀ A v L U) (tariff_fin w cal₀ A v L U) ?_
  intro y t h
  obtain ⟨P,hn,hc,rfl,tm,r,l,ev,sh,_⟩ := src y t (sub h)
  refine ⟨P,rfl,r,l,?_⟩
  intro z rel
  have d := Finset.prod_le_prod (s:=Finset.univ) (fun j _ => r.cost lo hu bound tr tm sh rel j)
  rw [Finset.prod_mul_distrib,charges] at d
  have b := upper _ _ h z ((identify r rfl).mpr rel)
  simp only [Pi.mul_apply,Function.comp_apply,weighed,chargePins]
  rw [mul_left_comm,←mul_assoc (TreeVolume.expense _ _)]
  exact mul_le_mul' d b

end
end CoulombR12.Restriction
