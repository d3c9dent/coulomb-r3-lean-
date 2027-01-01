import CoulombR12.Restriction.Source

/-! Measure-preserving restriction of the source and a Borel majorant on the recorded data. -/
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

include src in
theorem Source.project (root : H.verts) (v : ℝ) (pn : 0 < (n:ℝ)) (mu : Measurable u)
    (mr : MeasurableSet R) (mf : Measurable f) (ma : Measurable c₁)
    (le : c₁ ≤ weakFactor F.base A τ α Ω U) :
    ∃ R' g, MeasurableSet R' ∧ R' ⊆ R ∧ Measurable g ∧
      (∀ᵐ z ∂(iid F.base (Fin n)).prod (Measure.pi (clock q₀)), z ∈ R → z ∈ R') ∧
      Envelope F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f g ∧
      (∀ y t, (y,t) ∈ R' → ∀ z, FirstEquality.code q₀ (boxScaleP0 n v) (pack t z) =
        FirstEquality.code q₀ (boxScaleP0 n v) (picture α root use u i U Y₀ (y,t)) →
        c₁ y * f (y,t) ≤ g (pack t z)) := by
  let c := FirstEquality.code q₀ (boxScaleP0 n v)
  let d := picture α root use u i U Y₀
  let l := fun z : State n × Times q₀ => c₁ z.1 * f z
  have mc : Measurable c := code_meas ..
  have md : Measurable d := picture_meas pn mu
  have ml : Measurable l := (ma.comp measurable_fst).mul mf
  have : BorelSpace (Ed q₀ → PhasePoint) := inferInstance
  have : BorelSpace (Ed q₀ → Cell) := inferInstance
  have : BorelSpace ((Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) := Prod.borelSpace
  have : BorelSpace (PhasePoint × (Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) := Prod.borelSpace
  have : BorelSpace (Times q₀ × PhasePoint × (Ed q₀ → PhasePoint) × (Ed q₀ → Cell)) :=
    Prod.borelSpace
  obtain ⟨G,mG,ae,all⟩ := upper
    ((iid F.base (Fin n)).prod (Measure.pi (clock q₀))) mr (mc.comp md) ml
  let T := R ∩ {z | l z ≤ G (c (d z))}
  have me : MeasurableSet T := mr.inter (measurableSet_le ml (mG.comp (mc.comp md)))
  refine ⟨T,G ∘ c,me,inter_subset_left,mG.comp mc,?_,?_,?_⟩
  · filter_upwards [ae] with z h
    exact fun t => ⟨t,h t⟩
  · intro p z k all'
    apply all
    rintro ⟨y,t⟩ e eq
    obtain ⟨P,hn,hc,rfl,tm,r,fit,ac,sh,band,init,test⟩ := src y t e
    have he : t = times p := congrArg Prod.fst eq
    subst t
    have rel := (identify (α:=α) (root:=root) (use:=use) (s:=boxScaleP0 n v)
      r rfl (y₁:=points p z)).mp eq.symm
    have b := le (history P 0)
    rw [r.weak_eq tm α ac] at b
    exact (mul_le_mul_left b _).trans
      (all' P hn hc ⟨r,fit,rel,sh,band,init⟩ test)
  intro y t h z eq
  change l (y,t) ≤ G (c (pack t z))
  rw [show c (pack t z) = c (d (y,t)) from eq]
  exact h.2

end
end CoulombR12.Restriction
