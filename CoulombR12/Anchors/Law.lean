import CoulombR12.Anchors.Clock
import CoulombR12.Unmarked.Reference

/-! Density of the physical pin laws after forgetting the auxiliary block times. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Anchors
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
open TreeVolume (assign plant plant_at plant_zero plant_mp incoming)
open Restriction (support)
open MixedPins (Placed array value)
variable {B₁ : CoulombR12.Route.Frame H.verts a σ} {J₃ : SimpleGraph H.verts}
    {g₁ : Ed q₀ → RoughPin} {p₁ : H.verts → RoughPin}
    {E : Set (Config (Ed q₀))} {K₀ K₁ : ℝ}
    (loc : Placed B₁ q₀ root) (tree : q₀.tree.IsTree) (away : Away α root)
    (noblock : ∀ j, ¬paired q₀ j)
    (clear : ∀ j, ¬tagged U q₀ j)
open Unmarked (back start event)
open Volume (ordinaryLaw constant extent ceiling)
open Retiming (Schedule)

open Retiming (gross)
def shifted (ν : Ed q₀ → Measure RoughPin) (a σ : ℝ) (j : Ed q₀) :=
  if paired q₀ j then
    (ENNReal.ofReal (σ+a) • Measure.dirac (0:ℝ)).prod (volume : Measure PhasePoint) else ν j

lemma shifted_sigma [∀ j, IsFiniteMeasure (ν j)] (a σ : ℝ) (j : Ed q₀) :
    SigmaFinite (shifted ν a σ j) := by
  have f : IsFiniteMeasure (ENNReal.ofReal (σ+a) • Measure.dirac (0:ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold shifted; split <;> infer_instance

lemma push [∀ j, IsFiniteMeasure (ν j)] (a σ : ℝ) :
    MeasurePreserving (erase q₀) (Measure.pi (gross ν (blocks q₀) a σ))
      (Measure.pi (shifted ν a σ)) := by
  have g := shifted_sigma (ν:=ν) a σ
  apply measurePreserving_pi _ _ (f:=reset q₀)
  intro j
  by_cases h : paired q₀ j
  · simp only [shifted,gross,block,h,↓reduceIte]
    have m : MeasurePreserving (fun _ : ℝ => (0:ℝ)) (Retiming.timeLaw a σ)
        (ENNReal.ofReal (σ+a) • Measure.dirac (0:ℝ)) := by
      refine ⟨measurable_const,?_⟩
      rw [Measure.map_const,Retiming.timeLaw,Measure.restrict_apply_univ,
        Real.volume_Icc,sub_neg_eq_add]
    have r : reset q₀ j = Prod.map (fun _ : ℝ => (0:ℝ)) (id : PhasePoint → PhasePoint) := by
      ext x <;> simp [reset,h]
    rw [r]
    exact m.prod (MeasurePreserving.id volume)
  have e : reset q₀ j = id := funext fun _ => ite_eq_right h
  simp only [shifted,gross,block,h,↓reduceIte,e]
  exact MeasurePreserving.id _

def rate (a σ : ℝ) (w : Coordinates.Range) (cal : Calibration B)
    (A : Graph.Settings) (L : Volume.Shell q₀) (U : Set (Sym2 (Fin n))) (j : Ed q₀)
    (p : RoughPin) : ℝ≥0∞ :=
  if paired q₀ j then (ENNReal.ofReal (σ+a))⁻¹ * Volume.packed w cal A n (L.speed j) p
  else if tagged U q₀ j then ENNReal.ofReal (Volume.separateFactor cal A n (L.height j)) else 1

def crude (a σ : ℝ) (cal : Calibration B) (A : Graph.Settings) (L : Volume.Shell q₀)
    (U : Set (Sym2 (Fin n))) (j : Ed q₀) : ℝ≥0∞ :=
  if paired q₀ j then (ENNReal.ofReal (σ+a))⁻¹ * ENNReal.ofReal (n * Volume.flat B A n (L.speed j))
  else if tagged U q₀ j then ENNReal.ofReal (Volume.separateFactor cal A n (L.height j)) else 1

lemma rate_bound (j : Ed q₀) (p : RoughPin) :
    rate a σ w cal A L U j p ≤ crude a σ cal A L U j := by
  unfold rate crude
  split
  · unfold Volume.packed
    split
    · exact le_rfl
    rw [mul_zero]
    exact bot_le
  exact le_rfl

lemma rate_meas (j : Ed q₀) : Measurable (rate a σ w cal A L U j) := by
  unfold rate
  by_cases p : paired q₀ j
  · simp only [p,↓reduceIte]
    exact measurable_const.mul (Volume.packed_meas ..)
  simp only [p,↓reduceIte]
  exact measurable_const

lemma cost_finite (pos : 0 < σ+a) (j : Ed q₀) : crude a σ cal A L U j ≠ ⊤ := by
  unfold crude; split
  · exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr pos).ne')
      ENNReal.ofReal_ne_top
  split <;> simp

lemma scale_back (pos : 0 < σ+a) (f : RoughPin → ℝ≥0∞) :
    ((ENNReal.ofReal (σ+a) • Measure.dirac (0:ℝ)).prod (volume : Measure PhasePoint)).withDensity
      (fun p => (ENNReal.ofReal (σ+a))⁻¹ * f p) =
    ((Measure.dirac (0:ℝ)).prod volume).withDensity f := by
  have g := (ENNReal.ofReal_pos.mpr pos).ne'
  rw [Measure.prod_smul_left,withDensity_smul_measure]
  have h : (fun p => (ENNReal.ofReal (σ+a))⁻¹ * f p) = (ENNReal.ofReal (σ+a))⁻¹ • f := rfl
  rw [h,withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr g),smul_smul,
    ENNReal.mul_inv_cancel g ENNReal.ofReal_ne_top,one_smul]

lemma exact_law (pos : 0 < σ+a) (j : Ed q₀) :
    laws w cal A v L U j =
      (shifted (ordinaryLaw w B A v q₀) a σ j).withDensity (rate a σ w cal A L U j) := by
  by_cases h : paired q₀ j
  · have e : rate a σ w cal A L U j = fun p =>
        (ENNReal.ofReal (σ+a))⁻¹ * Volume.packed w cal A n (L.speed j) p :=
      funext fun p => ite_eq_left h
    have e' : Volume.tariff w cal A v L U j = Volume.packed w cal A n (L.speed j) :=
      funext fun p => ite_eq_left h
    rw [e,shifted,ite_eq_left h,scale_back pos,laws,Volume.law,clock,ite_eq_left h,e']
  have e : rate a σ w cal A L U j = fun _ =>
      if tagged U q₀ j then ENNReal.ofReal (Volume.separateFactor cal A n (L.height j)) else 1 :=
    funext fun p => ite_eq_right h
  rw [Volume.price_eq _ _ _ _ _ _ _ h,e,shifted,ite_eq_right h,withDensity_const]

end
end CoulombR12.Anchors
