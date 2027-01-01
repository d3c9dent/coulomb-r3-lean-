import CoulombR12.MixedPins.Exterior
import CoulombR3.Section3.PlainReading

/-! Read the measured history from a Borel table, retaining only the cell indices at restored edges. -/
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

variable {tags weak : Set (Sym2 H.verts)}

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

variable (a₁ : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ (u v₁) U Y₀ P)

include a₁
lemma visible (j : Ed q₀) : v₁ j ≤ P.t₁ := by
  obtain ⟨_,_,_,h,r⟩ := a₁.pay
  have q := r.times h.data _ (a₁.member j)
  rwa [put_eq] at q

lemma at_anchor (h : history P 0 = y₀) (j : H.verts) (l : Fin n) :
    watch l y₀ ((scene q₀ i v₁ (u v₁) U Y₀).L.anchor j) =
      history P ((scene q₀ i v₁ (u v₁) U Y₀).L.anchor j) l := by
  rw [watch,← h,a₁.runs _ (a₁.fits j),Layout.anchor,max_eq_left (le_max_right ..)]

lemma snap_datum (h : history P 0 = y₀) (α : Orientation q₀) (use : Set (Ed q₀)) (j : Ed q₀)
    (f : j.val ∈ q₀.order.forest.edgeSet) :
    snap α use u i U Y₀ (y₀,v₁) j = datum α use v₁ (scene q₀ i v₁ (u v₁) U Y₀) P j := by
  simp only [snap,datum,f,true_and]
  split
  · rw [at_anchor a₁ h,at_anchor a₁ h,Layout.anchor,cast_zero _ (le_max_right ..)]
    rfl
  rw [watch,watch,← h,a₁.runs _ (visible a₁ j)]
  rfl

lemma snap_truth (h : history P 0 = y₀) (α : Orientation q₀) (use : Set (Ed q₀)) (j : Ed q₀)
    (f : lost q₀ j) : snap α use u i U Y₀ (y₀,v₁) j = truth α v₁ P j := by
  unfold lost at f
  simp only [snap,f,false_and,and_false,↓reduceIte]
  rw [watch,watch,← h,a₁.runs _ (visible a₁ j)]
  rfl

lemma identify (h : history P 0 = y₀) :
    code q₀ s (pack v₁ y₁) = code q₀ s (picture α root use u i U Y₀ (y₀,v₁)) ↔
      Related α root use v₁ (scene q₀ i v₁ (u v₁) U Y₀) s P y₁ := by
  simp only [FirstEquality.code,picture,TreeVolume.pack,Prod.mk.injEq,at_anchor a₁ h]
  constructor
  · rintro ⟨_,e,h₁,h₂⟩
    refine ⟨e,fun j g => ?_,fun j g => ?_⟩
    · simpa only [show ¬lost q₀ j from not_not.mpr g,↓reduceIte,snap_datum a₁ h α use j g]
        using congrFun h₁ j
    simpa only [g,↓reduceIte,snap_truth a₁ h α use j g] using congrFun h₂ j
  intro b
  refine ⟨rfl,b.root,?_,?_⟩
  · funext j
    split
    · rfl
    rename_i l
    have e := not_not.mp (show ¬(j.val ∉ q₀.order.forest.edgeSet) from l)
    exact (b.kept j e).trans (snap_datum a₁ h α use j e).symm
  funext j
  split
  · rename_i l; rw [snap_truth a₁ h α use _ l]; exact b.free j l
  rfl

end
end CoulombR12.Restriction
