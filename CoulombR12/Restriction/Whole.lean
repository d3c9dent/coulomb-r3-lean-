import CoulombR12.Restriction.Empty

/-! Unweighted rough event and distribution of the fifth-root gain for the full tree. -/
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


theorem whole_holder {X : Type} [MeasurableSpace X] {ν : Measure X} {g : X → ℝ≥0∞}
    (mg : Measurable g) :
    (∫⁻ x, g x ∂ν) ≤ (∫⁻ x, (g x) ^ (5/4:ℝ) ∂ν) ^ (4/5:ℝ) *
      (ν {x | g x ≠ 0}) ^ (1/5:ℝ) := by
  let E := {x | g x ≠ 0}
  have me : MeasurableSet E := (measurableSet_eq_fun mg (measurable_const (a:=(0:ℝ≥0∞)))).compl
  let l := E.indicator (fun _ => (1:ℝ≥0∞))
  have ml : Measurable l := measurable_const.indicator me
  have hpq : Real.HolderConjugate (5/4 : ℝ) 5 := by constructor <;> norm_num
  have a : ∀ q, g q * l q = g q := by intro q; by_cases v : g q = 0 <;> simp [l,E,v]
  have d : ∀ q, (l q) ^ (5:ℝ) = l q := by
    intro q
    by_cases v : g q = 0 <;> simp [l,E,v]
  have r := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq mg.aemeasurable ml.aemeasurable
  have b : (∫⁻ x, l x ∂ν) = ν E := lintegral_indicator_one me
  simp only [Pi.mul_apply,a,d,b,show 1 / (5 / 4:ℝ) = 4/5 by norm_num] at r
  exact r

include prep plan env in
theorem Envelope.whole (mg : Measurable g) (le : ∀ y, f y ≤ 1)
    (rough : ((Measure.pi (laws w cal₀ A v L U)).prod volume) (support g) ≤ B₂) :
    integrate (laws w cal₀ A v L U) g ≤
      (volume (ball w F.base) * outside (laws w cal₀ A v L U) U ∅ S L₀) ^ (4/5:ℝ) *
      B₂ ^ (1/5:ℝ) :=
  (whole_holder mg).trans (mul_le_mul'
    (ENNReal.rpow_le_rpow (env.moment prep plan mg le (.inr rfl)) (by norm_num))
    (ENNReal.rpow_le_rpow rough (by norm_num)))

include prep plan src in
theorem Source.by_chords (mt : Measurable τ) (mr : MeasurableSet R) (mf : Measurable f)
    (le : ∀ y, f y ≤ 1)
    (rough : ∀ g, Measurable g →
      Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g →
      ((Measure.pi (laws w cal₀ A v L U)).prod MeasureTheory.volume) (support g) ≤ B₂) :
    payment F.base Ω R f ≤ factor F w A Z v k b q₀ *
      ((MeasureTheory.volume (ball w F.base) * outside (laws w cal₀ A v L U) U ∅ S L₀) ^
        (4/5:ℝ) * B₂ ^ (1/5:ℝ)) := by
  obtain ⟨g,mg,e,b⟩ := src.upper prep plan mt mr mf
  exact b.trans (mul_le_mul_right (e.whole prep plan mg le (rough g mg e)) _)

end
end CoulombR12.Restriction
