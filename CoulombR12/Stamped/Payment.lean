import CoulombR12.Stamped.Prices

/-! Both estimates for the same source with or without an interior subgraph. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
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

open Restriction (Source Envelope Prepared Plan Majorant)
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
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

open TreeVolume (stamp bridges)
open Restriction (localCost margin)
open Volume (ordinaryLaw ceiling)
open Counting (feasible prob Tags)
variable {P₁ : ℝ}

variable (within₀ : Within σ P₁ q₀ ask)
open TreeVolume (infR spanR)

variable (covered : Covers q₀ U D₀ S)

variable (n₃ : 3 ≤ (n:ℝ)) (l : 1 ≤ L₀)
    (no : ∀ j, paired q₀ j → tagged U q₀ j)

include src prep plan major within₀ covered n₃ l in
lemma by_bins (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (mh : Measurable h) :
    payment F.base Ω R f ≤ Restriction.factor F w A Z v k b q₀ *
      (localCost (laws w cal₀ A v L U) D₀ h * stampedCost w F.base A q₀ U D₀ S P₁) :=
  (designated src prep plan major within₀ covered mt mr mf mh).trans
    (mul_le_mul_right (mul_le_mul_right (stamped w F.base A n₃ l) _) _)

include src prep plan major covered n₃ l no in
lemma by_mass (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (mh : Measurable h) :
    payment F.base Ω R f ≤ Restriction.factor F w A Z v k b q₀ *
      (localCost (laws w cal₀ A v L U) D₀ h * ordinaryCost w F.base A q₀ U S) :=
  (src.designated prep plan major mt mr mf mh).trans
    (mul_le_mul_right (mul_le_mul_right (unstamped prep covered n₃ l no) _) _)

variable (plain : Plan F A q₀ m u U α root ∅ S J₂ ask)
    (all₀ : Covers q₀ U ∅ S)

include src prep plain within₀ all₀ n₃ l in
lemma plain_bins (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (le : ∀ y, f y ≤ 1) :
    payment F.base Ω R f ≤ Restriction.factor F w A Z v k b q₀ *
      (volume (Restriction.ball w F.base) * stampedCost w F.base A q₀ U ∅ S P₁) := by
  rw [←Restriction.root_cost w F.base (laws w cal₀ A v L U)]
  exact by_bins src prep plain (Restriction.empty_major prep le) within₀ all₀ n₃ l
    mt mr mf (Restriction.root_meas ..)

include src prep plain all₀ n₃ l no in
lemma plain_mass (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (le : ∀ y, f y ≤ 1) :
    payment F.base Ω R f ≤ Restriction.factor F w A Z v k b q₀ *
      (volume (Restriction.ball w F.base) * ordinaryCost w F.base A q₀ U S) := by
  rw [←Restriction.root_cost w F.base (laws w cal₀ A v L U)]
  exact by_mass src prep plain (Restriction.empty_major prep le) all₀ n₃ l no
    mt mr mf (Restriction.root_meas ..)

end
end CoulombR12.Stamped
