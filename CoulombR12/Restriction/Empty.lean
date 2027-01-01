import CoulombR12.Restriction.Pay

/-! Unspecified integral, including the full moment of order 5/4 without a choice of attaining trajectory. -/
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
open MixedPins (weakPrice totalPrice equal extCost graph paid room pathTime)
variable {D₀ : Finset (Ed q₀)} {L₀ ρ₁ : ℝ} {c₂ : ℝ≥0∞}
    {p₀ : Ed q₀ → RoughPin}
    {ν : Ed q₀ → Measure RoughPin} {h : Config (Ed q₀) → ℝ≥0∞} {B₂ : ℝ≥0∞}
open Volume (laws)
open TreeVolume (integrate)
variable (prep : Prepared F w cal₀ A Λ d M ε D Z v C₀ C L₀ k b n J₁)
    (plan : Plan F A q₀ m u U α root ∅ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

def rootFee (w : Coordinates.Range) (B : VlasovBackground) (q₀ : Branch H) :=
  fun y : Config (Ed q₀) => (ball w B).indicator (fun _ => (1:ℝ≥0∞)) y.2

lemma root_meas (w : Coordinates.Range) (B : VlasovBackground) (q₀ : Branch H) :
    Measurable (rootFee w B q₀) :=
  (measurable_const.indicator measurableSet_closedBall).comp measurable_snd

lemma root_cost (w : Coordinates.Range) (B : VlasovBackground) (ν : Ed q₀ → Measure RoughPin) :
    localCost ν ∅ (rootFee w B q₀) = MeasureTheory.volume (ball w B) := by
  simp only [localCost,lmarginal_empty,rootFee]
  exact lintegral_indicator_one measurableSet_closedBall

include prep in
lemma empty_major (le : ∀ y, f y ≤ 1) :
    Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f ∅
      (rootFee w F.base q₀) := by
  intro p z q _ P hn hc a t
  have e := realized_root prep.ready.bounds hn a.real root
  rw [←a.rel.root] at e
  rw [rootFee,indicator_of_mem (show z ∈ ball w F.base from e),totalPrice,Finset.prod_empty,
    one_mul,ENNReal.rpow_one]
  exact le _

include prep plan env in
lemma Envelope.moment (mg : Measurable g) (le : ∀ y, f y ≤ 1)
    (mode : ρ₁ = 1 ∨ ρ₁ = 5/4) :
    integrate (laws w cal₀ A v L U) (fun q => g q ^ ρ₁) ≤
      MeasureTheory.volume (ball w F.base) * outside (laws w cal₀ A v L U) U ∅ S L₀ := by
  rw [←root_cost w F.base (laws w cal₀ A v L U)]
  apply integrate_margin (mg.pow_const _) (root_meas ..)
  intro p z
  have t := env.power prep plan (empty_major prep le) mg mode p z
  have e : rootFee w F.base q₀ (p,z) ^ ρ₁ = rootFee w F.base q₀ (p,z) := by
    have hp : 0 < ρ₁ := by rcases mode with rfl|rfl <;> norm_num
    by_cases l : z ∈ ball w F.base
    · simp [rootFee,l]
    simp [rootFee,l,ENNReal.zero_rpow_of_pos hp]
  rwa [e] at t

include prep plan src in
theorem Source.plain (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (le : ∀ y, f y ≤ 1) :
    payment F.base Ω R f ≤ factor F w A Z v k b q₀ *
      (MeasureTheory.volume (ball w F.base) * outside (laws w cal₀ A v L U) U ∅ S L₀) := by
  rw [←root_cost w F.base (laws w cal₀ A v L U)]
  exact src.designated prep plan (empty_major prep le) mt mr mf (root_meas ..)

end
end CoulombR12.Restriction
