import CoulombR12.FullMark.Reading

/-! Full marked-pair estimate with inverse weight for either measured law, prior to the other pin integrations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FullMark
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

variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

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
open MarkPins (approx cutoffV Echo)
attribute [local irreducible] Density.move
variable {R P₁ : ℝ} {J₁ : Set PhasePoint} {z₁ z₂ : PhasePoint} {L : Volume.Shell q₀}
    {i₀ j₀ : Fin n}
open Measured (Frame Data Ready tolerance multiplier flight anchor)
open MarkPins (enlarged)
open Returns (Weights Threshold Buffered returnCondition)
open FirstEquality (power power_plus power_le)

variable {E : Set (PhasePoint × RoughPin)}
    (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (g : Prices F w cal₀ A M C₀ v η n J₁) (tag : tagged U q₀ j₁)
    (live : ∀ x ∈ E,
      Reading F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L j₁ s x)
include r₀ g tag live

theorem encounter_fullmark :
    inverse F.base A n (L.speed j₁) *
      (volume.prod (Volume.laws w cal₀ A v L U j₁)) E ≤ power n (exponent A v η) := by
  rcases E.eq_empty_or_nonempty with e|⟨x,hx⟩
  · rw [e,measure_empty,mul_zero]; exact bot_le
  obtain ⟨P,hn,hc,t,y,a,_,_,l⟩ := live x hx
  have sc := Data.scale r₀.toFrame a tag
  have lo := (Data.bounds a tag).1
  by_cases pair : paired q₀ j₁
  · have b := Data.anchor_in a j₁
    rw [l pair] at b
    have h := g.volume.pair _ s sc lo ⟨b.1,b.2.trans a.real.ends⟩ (discard '' E)
    have f := packed w cal₀ A v L U j₁ pair E
    refine le_trans ?_ (g.pair _ sc.pos)
    apply mul_le_mul_right
    refine f.trans (mul_le_mul_right (h ?_) _)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨_,_,_,v₁,y₁,c,d,e,k⟩ := live z hz
    change DatedPin.Block _ _ _ _ _ _ z.1 z.2.2
    rw [e,←k pair]
    exact paired_test r₀.toFrame c tag d pair
  have ctrl := r₀.fees.control q₀ ((Volume.top_pos w).le.trans r₀.lo) r₀.hi j₁
  let _ : IsFiniteMeasure (Volume.ordinaryLaw w F.base A v q₀ j₁) :=
    ⟨ctrl.mass.trans_lt ENNReal.ofReal_lt_top⟩
  have b := g.volume.alone _ sc lo ctrl (Volume.extent_pos w F.base) E
  rw [Volume.price_eq _ _ _ _ _ _ _ pair,ite_eq_left tag,Measure.prod_smul_right,
    smul_apply,smul_eq_mul]
  refine le_trans ?_ (g.alone _ _ sc.pos (Data.height r₀.toFrame a tag pair).2)
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply b
  intro z hz
  obtain ⟨_,_,_,v₁,y₁,c,d,e,_⟩ := live z hz
  rw [e]
  exact separate_test r₀.toFrame c tag d pair

end
end CoulombR12.FullMark
