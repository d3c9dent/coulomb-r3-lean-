import CoulombR12.CutVisits.Limit

/-! Average over the two endpoint balls. No measurability of the universal perturbation condition is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutAverage
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}
open Returns.Chart (Twin)
open AnchorMeasure (allows amount amount_meas roots integrate)
open Interior (size size_center)
open CutControl (ends Fits Large Aligned Allowed)
variable {τ : ℝ} {L : Volume.Shell a₀.q} {A : Graph.Settings} {cal : Calibration F.base}
    {ν : Ed a₀.q → Measure RoughPin} [∀ j, SigmaFinite (ν j)]
    {E : Set (Space a₀)} {K : Set Twin} {M M₁ : ℝ≥0∞}
    {B : Type} [MeasurableSpace B] [StandardBorelSpace B]
    {s₀ : Set B} {record : B → Space a₀} {initial : B → Fin n → PhasePoint}

def whole (s₀ : Set B) (record : B → Space a₀)
    (initial : B → Fin n → PhasePoint) (d₀ : Line a₀ N) (r : ℝ) (K : Set Twin) :=
  record '' {h ∈ s₀ | closedBall (ends d₀ (initial h)) r ⊆ K}

lemma twin (z : Twin) (r : ℝ) : volume (closedBall z r) = size r ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [←closedBall_prod_same,Measure.volume_eq_prod PhasePoint PhasePoint,Measure.prod_prod,
    size_center,size_center,sq]

omit [StandardBorelSpace B] in
lemma ends_meas (d₀ : Line a₀ N) (mi : Measurable initial) :
    Measurable fun h => ends d₀ (initial h) :=
  ((measurable_pi_apply _).comp mi).prodMk ((measurable_pi_apply _).comp mi)

theorem transfer (ν : Ed a₀.q → Measure RoughPin) [∀ j, SigmaFinite (ν j)]
    (ms : MeasurableSet s₀) (mr : Measurable record) (mi : Measurable initial)
    (mk : MeasurableSet K) (r : ℝ) (d₀ : Line a₀ N) :
    ∃ U : Set (Twin × Space a₀), MeasurableSet U ∧
      (∀ z y, (z,y) ∈ U → z ∈ K ∧ ∃ h ∈ s₀, record h = y ∧ dist z (ends d₀ (initial h)) ≤ r) ∧
      size r ^ 2 * innerLaw ν (internal a₀) (whole s₀ record initial d₀ r K) ≤
        volume.prod (innerLaw ν (internal a₀)) U := by
  have : StandardBorelSpace (Inner (internal a₀)) := Interior.standardInner
  have : StandardBorelSpace Twin := standardBorel_of_polish
  let G := {p : B × Twin | p.2 ∈ K ∧ dist p.2 (ends d₀ (initial p.1)) ≤ r}
  have mg : MeasurableSet G := (measurable_snd mk).inter
    (measurableSet_le (measurable_snd.dist ((ends_meas d₀ mi).comp measurable_fst)) measurable_const)
  let T := {h ∈ s₀ | size r ^ 2 ≤ volume (Prod.mk h ⁻¹' G)}
  have mt : MeasurableSet T := ms.inter (measurableSet_le measurable_const
    (measurable_measure_prodMk_left mg))
  obtain ⟨t,U,ht,mU,real,lower⟩ :=
    Projection.average (innerLaw ν (internal a₀)) volume mt mr mg
      (b:=size r ^ 2) (fun _ e => e.2)
  refine ⟨U,mU,?_,le_trans (mul_le_mul_right (measure_mono ?_) _) lower⟩
  · intro x y u
    obtain ⟨h,m,e,l,d⟩ := real x y u
    exact ⟨l,h,m.1,e,d⟩
  rintro _ ⟨h,⟨m,sub⟩,rfl⟩
  apply ht.sub
  refine ⟨h,⟨m,?_⟩,rfl⟩
  rw [← twin (ends d₀ (initial h))]
  exact measure_mono fun x hx => ⟨sub hx,hx⟩

end
end CoulombR12.CutAverage
