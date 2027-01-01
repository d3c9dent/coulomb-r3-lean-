import CoulombR12.Unmarked.Reindex

/-! Control of the true free and bridge laws after transferring edges to vertices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Unmarked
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
open Volume (ordinaryLaw constant extent ceiling)
variable (large : extent w F.base ≤ ForceTree.window F C)

include clear noblock in
lemma plain_law (j : Ed q₀) :
    laws w cal₀ A v L U j = ordinaryLaw w F.base A v q₀ j := by
  rw [Volume.price_eq w cal₀ A v L U j (noblock j),ite_eq_right (clear j),one_smul]

include prep in
lemma control (j : Ed q₀) :
    TreeVolume.Control A.Tbar F.base.T (extent w F.base) (ceiling w F.base A)
      (constant w F.base A * Real.log n ^ 3) (ordinaryLaw w F.base A v q₀ j) :=
  prep.ready.fees.control q₀ ((Volume.top_pos w).le.trans prep.ready.lo) prep.ready.hi j

include prep in
lemma ordinary_finite (j : Ed q₀) : IsFiniteMeasure (ordinaryLaw w F.base A v q₀ j) :=
  (control prep j).fin

include prep tree in
lemma vertex_mass (x : H.verts) :
    assign tree root (ordinaryLaw w F.base A v q₀) x univ ≤ ENNReal.ofReal (ceiling w F.base A) := by
  rw [assign]; split
  · exact (control prep _).mass
  rw [measure_univ]
  exact ENNReal.one_le_ofReal.mpr (le_max_left ..)

include prep tree in
lemma vertex_finite (x : H.verts) :
    IsFiniteMeasure (assign tree root (ordinaryLaw w F.base A v q₀) x) :=
  ⟨(vertex_mass prep tree x).trans_lt ENNReal.ofReal_lt_top⟩

include prep tree loc large in
theorem reference (J₂ : SimpleGraph H.verts) :
    ∃ μ : H.verts → Measure R3, (∀ i, IsProbabilityMeasure (μ i)) ∧
      Integrals.Laws B₁ J₂ (fun _ => True) C (constant w F.base A) 3 F n
        (assign tree root (ordinaryLaw w F.base A v q₀)) μ := by
  let ν := assign tree root (ordinaryLaw w F.base A v q₀)
  have ctrl (x : H.verts) (hx : 0 < B₁.G.dist B₁.root x) :
      TreeVolume.Control a σ (ForceTree.window F C) (ceiling w F.base A)
        (constant w F.base A * Real.log n ^ 3) (ν x) := by
    have ne : x ≠ root := by rintro rfl; rw [loc.start,SimpleGraph.dist_self] at hx; omega
    conv => arg 1; rw [prep.lim.length]
    rw [show ν x =
      ordinaryLaw w F.base A v q₀ (incoming tree root ⟨x,ne⟩) by simp [ν,assign,ne]]
    exact (control prep _).weaken ((Volume.extent_pos ..).trans_le large) large le_rfl le_rfl
  have pick (x : H.verts) : ∃ μ : Measure R3, IsProbabilityMeasure μ ∧
      (0 < B₁.G.dist B₁.root x → ν x ≤ CoulombR12.Route.major (constant w F.base A) 3 n •
        FreePin.ref a σ (ForceTree.window F C) μ) := by
    by_cases h : 0 < B₁.G.dist B₁.root x
    · obtain ⟨μ,m,b⟩ := (ctrl x h).dom
      refine ⟨μ,m,fun _ => ?_⟩
      norm_num [CoulombR12.Route.major]
      exact b
    exact ⟨Measure.dirac 0,inferInstance,fun y => (h y).elim⟩
  choose μ m b using pick
  exact ⟨μ,m,fun x _ p => ⟨b x p,fun _ _ => (ctrl x p).symm.interior _ _⟩⟩

end
end CoulombR12.Unmarked
