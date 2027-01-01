import CoulombR12.Unmarked.Time

/-! Reindex the edges by their children with sigma-finite translation measures. -/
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


section
variable {V : Type*} [Fintype V]
theorem slices (ν : V → Measure RoughPin) [∀ v, SigmaFinite (ν v)]
    (free : V → Prop) [DecidablePred free] {E : Set (V → RoughPin)} (hE : MeasurableSet E) :
    Measure.pi ν E =
      ∫⁻ fixed, Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E)
        ∂(Measure.pi fun v : {v // ¬ free v} => ν v) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => RoughPin) free
  have hp := measurePreserving_piEquivPiSubtypeProd ν free
  have hm := e.symm.measurable hE
  have he : Measure.pi ν E = (Measure.map e (Measure.pi ν)) (e.symm ⁻¹' E) := by
    rw [Measure.map_apply e.measurable hm, ← preimage_comp]
    simp
  rw [he, hp.map_eq, Measure.prod_apply_symm hm]
  rfl

/-- Fixing pins to prescribed values is exactly replacing their marginals by
Dirac measures, so bounds using the original free marginals apply to every
prescribed configuration. -/
theorem dirac (ν : V → Measure RoughPin) [∀ v, SigmaFinite (ν v)]
    (free : V → Prop) [DecidablePred free] (fixed : {v // ¬ free v} → RoughPin)
    {E : Set (V → RoughPin)} (hE : MeasurableSet E) :
    Measure.pi (fun v => if h : free v then ν v else Measure.dirac (fixed ⟨v, h⟩)) E =
      Measure.pi (fun v : Subtype free => ν v) (roughPinSection free fixed E) := by
  let μ (v : V) : Measure RoughPin :=
    if h : free v then ν v else Measure.dirac (fixed ⟨v, h⟩)
  let : ∀ v, SigmaFinite (μ v) := fun v => by
    by_cases h : free v
    · simp only [μ, dite_eq_left h]
      infer_instance
    · simp only [μ, dite_eq_right h]
      infer_instance
  have hfree : (fun v : Subtype free => μ v) = fun v : Subtype free => ν v := by
    funext v
    simp [μ, v.property]
  have hfixed : (fun v : {v // ¬ free v} => μ v) = fun v => Measure.dirac (fixed v) := by
    funext v
    simp [μ, v.property]
  have hdirac : Measure.pi (fun v => Measure.dirac (fixed v)) = Measure.dirac fixed := by
    apply Measure.pi_eq
    intro S hS
    classical
    rw [Measure.dirac_apply' _ (MeasurableSet.pi countable_univ fun v _ => hS v)]
    by_cases h : ∀ v, fixed v ∈ S v
    · simp [h, Measure.dirac_apply', hS]
    · obtain ⟨v, hv⟩ := not_forall.mp h
      rw [indicator_of_notMem (show fixed ∉ Set.pi univ S from mt Set.mem_univ_pi.mp h)]
      exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [Measure.dirac_apply', hS, hv])).symm
  change Measure.pi μ E = _
  rw [slices μ free hE, hfree, hfixed, hdirac, lintegral_dirac]


end

open TreeVolume (index Down receive receive_m)
lemma plant_sigma (tree : q₀.tree.IsTree) (away : Away α x)
    (ν : Ed q₀ → Measure RoughPin) [∀ j, SigmaFinite (ν j)] :
    MeasurePreserving (plant tree away) (Measure.pi ν) (Measure.pi (assign tree x ν)) := by
  let D := fun y : H.verts => y ≠ x
  let u := fun _ : {y // ¬ D y} => (0 : RoughPin)
  let μ := assign tree x ν
  let e := index tree away
  let f := MeasurableEquiv.piCongrLeft (fun _ : Down x => RoughPin) e
  have v (y : Down x) : μ y = ν (e.symm y) := by simp [μ,assign,y.property,e,index]
  let ins (y : H.verts) : SigmaFinite (μ y) := by
    unfold μ assign; split <;> infer_instance
  have t : (fun j => μ (e j)) = ν := by
    ext1 j
    rw [v,e.symm_apply_apply]
  have mp := measurePreserving_piCongrLeft (fun y : Down x => μ y) e
  rw [t] at mp
  have f₁ : MeasurePreserving f (Measure.pi ν) (Measure.pi (fun y : Down x => μ y)) := mp
  have g : MeasurePreserving (receive D u) (Measure.pi (fun y : Down x => μ y)) (Measure.pi μ) := by
    refine ⟨receive_m D u,Measure.ext fun E mE => ?_⟩
    rw [Measure.map_apply (receive_m D u) mE]
    have k := dirac μ D u mE
    have eq : (fun y => if h : D y then μ y else Measure.dirac (u ⟨y,h⟩)) = μ := by
      funext y
      unfold μ assign u D; split <;> rfl
    rw [eq] at k
    exact k.symm
  exact g.comp f₁



end
end CoulombR12.Anchors
