import CoulombR12.Anchors.Clock

/-! Measurable raw event covering the actual pin array including the measured root time. -/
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

def raw (a σ : ℝ) (E : Set (Config (Ed q₀))) :=
  {z : Config (Ed q₀) | (erase q₀ z.1,z.2) ∈ E ∧ ∀ j ∈ blocks q₀, (z.1 j).1 ∈ Icc (-a) σ}

lemma raw_meas (me : MeasurableSet E) : MeasurableSet (raw a σ E) := by
  rw [raw,ofPred_and]
  refine (me.preimage (((erase_meas q₀).comp measurable_fst).prodMk measurable_snd)).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_Icc.preimage ((measurable_pi_apply j).comp measurable_fst).fst

def actual (α : Orientation q₀) (i : ℕ) (root : H.verts) (u : Times q₀ → H.verts → ℝ)
    (U : Set (Sym2 (Fin n))) (Y₀ : Set (Sym2 H.verts)) (E : Set (Config (Ed q₀))) :=
  {z : Config H.verts | (read α z.1,z.2) ∈ E ∧ z.1 root = 0 ∧
    array α i (u (times (read α z.1))) U Y₀ (read α z.1) = z.1}

variable (mu : Measurable u)

include tree away in
lemma restore (p : H.verts → RoughPin) (zero : p root = 0) :
    array α i (u (times (read α p))) U Y₀ (read α p) = (schedule α i mu U Y₀).pins p := by
  funext v
  by_cases h : v = root
  · subst v
    have t : ¬∃ j, α.child j = root := fun ⟨j,v⟩ => away.ne j v
    rw [(schedule α i mu U Y₀).fixed p (start_free away),zero]
    simp [array,t]
  let j := incoming tree root ⟨v,h⟩
  have e : α.child j = v := (away.endpoints tree ⟨v,h⟩).1
  rw [←e,MixedPins.entry (inject tree away),value]
  by_cases t : paired q₀ j
  · rw [ite_eq_left t]
    simp only [Retiming.Schedule.pins,schedule,ite_eq_left ((child tree away j).mpr t)]
    have g : (read α p j).2 = (p (α.child j)).2 := by
      simp [read,erase,reset,Unmarked.back,t]
    rw [g]
    rfl
  rw [ite_eq_right t,(schedule α i mu U Y₀).fixed p ((child tree away j).not.mpr t)]
  exact ite_eq_right t

include tree away in
lemma cover :
    Retiming.Covers a σ (schedule α i mu U Y₀) (event α root (raw a σ E))
      (actual α i root u U Y₀ E) := by
  rintro p z ⟨zero,nz,check⟩
  constructor
  · change (read α ((schedule α i mu U Y₀).pins p),z) ∈ E ∧ _
    simp only [unchanged tree away,(schedule α i mu U Y₀).fixed p (start_free away)]
    exact ⟨nz,zero,restore tree away mu p zero⟩
  intro x h
  obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp h
  exact check j t

def anchor (B₁ : CoulombR12.Route.Frame H.verts a σ) (α : Orientation q₀)
    (i : ℕ) (root : H.verts) (u : Times q₀ → H.verts → ℝ) (U : Set (Sym2 (Fin n)))
    (Y₀ : Set (Sym2 H.verts)) (p : H.verts → RoughPin) :=
  MixedPins.atRoot B₁ (MixedPins.clockAt q₀ i root (u (times (read α p))) U Y₀ (read α p))

lemma anchor_meas (B₁ : CoulombR12.Route.Frame H.verts a σ) (α : Orientation q₀)
    (i : ℕ) (root : H.verts) (mu : Measurable u) (U : Set (Sym2 (Fin n)))
    (Y₀ : Set (Sym2 H.verts)) : Measurable (anchor B₁ α i root u U Y₀) := by
  have tm : Measurable (fun p => times (read α p)) := measurable_pi_iff.mpr fun j =>
    ((measurable_pi_apply j).comp ((erase_meas q₀).comp (Unmarked.back_meas α))).fst
  have h : Measurable (fun p => MixedPins.clockAt q₀ i root (u (times (read α p))) U Y₀
      (read α p)) := (FirstEquality.anchor_meas mu _).comp tm
  have g : Measurable (MixedPins.atRoot B₁) := by
    apply Measurable.subtype_mk
    have e : (fun t => (MixedPins.atRoot B₁ t).val) = (Icc (-a) σ).indicator id := by
      funext t
      by_cases b : t ∈ Icc (-a) σ <;> simp [MixedPins.atRoot,b]
    change Measurable (fun t => (MixedPins.atRoot B₁ t).val)
    rw [e]; exact measurable_id.indicator measurableSet_Icc
  exact g.comp h

end
end CoulombR12.Anchors
