import CoulombR12.Restriction.Iterate

/-! Designated payments, and the Hölder alternative for an unweighted rough section. -/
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
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

variable (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
include prep plan src mt mr mf in
lemma Source.upper :
    ∃ g, Measurable g ∧
      Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g ∧
      payment F.base Ω R f ≤ factor F w A Z v k b q₀ * integrate (laws w cal₀ A v L U) g :=
  src.volume (prep.chart β) prep.ready.lo prep.ready.hi prep.ready.slots prep.ready.bounds
    prep.trace mt plan.mu mr mf plan.home

include prep plan src mt mr mf major in
theorem Source.designated (mh : Measurable h) :
    payment F.base Ω R f ≤ factor F w A Z v k b q₀ *
      (localCost (laws w cal₀ A v L U) D₀ h * outside (laws w cal₀ A v L U) U D₀ S L₀) := by
  obtain ⟨g,mg,e,b⟩ := src.upper prep plan mt mr mf
  exact b.trans (mul_le_mul_right (e.bound prep plan major mg mh) _)

def support (g : Config (Ed q₀) → ℝ≥0∞) := {x | g x ≠ 0}

lemma measurable_support (mg : Measurable g) : MeasurableSet (support g) :=
  (measurableSet_eq_fun mg (measurable_const (a:=(0:ℝ≥0∞)))).compl

def sectionCost (ν : Ed q₀ → Measure RoughPin) (D₀ : Finset (Ed q₀))
    (E : Set (Config (Ed q₀))) (p : Ed q₀ → RoughPin) (z : PhasePoint) :=
  (Measure.pi fun i : ↥(D₀ᶜ) => ν i.val)
    {y | (updateFinset p D₀ᶜ y,z) ∈ E}

lemma section_eq (mg : Measurable g) (p : Ed q₀ → RoughPin) (z : PhasePoint) :
    lmarginal ν D₀ᶜ (onSet (fun q => g (q,z))) p = sectionCost ν D₀ (support g) p z := by
  let π := fun y => (updateFinset p D₀ᶜ y,z)
  have b : Measurable π := measurable_updateFinset.prodMk measurable_const
  unfold lmarginal onSet
  simp only [←Set.indicator_comp_right]
  exact lintegral_indicator_one ((measurable_support mg).preimage b)

include env prep plan major in
theorem Envelope.holder_bound (mg : Measurable g) (mh : Measurable h)
    (control : ∀ p z, sectionCost (laws w cal₀ A v L U) D₀ (support g) p z ≤ B₂) :
    integrate (laws w cal₀ A v L U) g ≤ localCost (laws w cal₀ A v L U) D₀ h *
      (outside (laws w cal₀ A v L U) U D₀ S L₀ ^ (4/5:ℝ) * B₂ ^ (1/5:ℝ)) := by
  apply integrate_margin mg mh
  intro p z
  have m : Measurable (fun q => g (q,z)) := mg.comp (measurable_id.prodMk measurable_const)
  refine (holder m (env.power prep plan major mg (.inr rfl) p z)).trans ?_
  rw [section_eq mg]
  exact mul_le_mul_right (mul_le_mul_right (ENNReal.rpow_le_rpow (control p z) (by norm_num)) _) _

end
end CoulombR12.Restriction
