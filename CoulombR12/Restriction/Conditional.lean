import CoulombR12.Restriction.Sector
import CoulombR12.Restriction.Cost

/-! Integrate the exterior of a Borel envelope at either exponent without assuming attainment. -/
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
    (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (pr : Proper q₀.order) (home : q₀.order.z root = root) (away : Away α root)
    (scope : Exterior (list q₀ U S) (low q₀ U S) m)
    (delta : w.δ' ≤ w.p.deltaStar) (term : Graph.Terminal w D Z n) (ok : room w cal₀ A n)
    (lim : ForceTree.Limits F cal₀ w A Λ C M (pathTime w σ Z k b) (100*D) 2 n)
    (pay : paid w F A n L₀)
    (dis : Disjoint D₀ S) (fx : Fixed S u) (sector : Sector F A q₀ U D₀ S J₂ ask)

include r₀ pr home away scope delta term ok lim pay env dis fx sector in
theorem Envelope.exterior (mode : ρ₁ = 1 ∨ ρ₁ = 5/4) (mg : Measurable g)
    (inner : Internal F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f
      D₀ S p₀ z₁ ρ₁ c₂) :
    lmarginal (Volume.laws w cal₀ A v L U) S (fun q => g (q,z₁) ^ ρ₁) p₀ ≤
      c₂ * extCost q₀ U S L₀ := by
  have hp : 0 < ρ₁ := by rcases mode with rfl | rfl <;> norm_num
  have mf : Measurable (fun q => g (q,z₁) ^ ρ₁) :=
    (mg.comp (measurable_id.prodMk measurable_const)).pow_const _
  apply MixedPins.exterior_sup (β:=β) (i:=i) (t₀:=u (times p₀)) (Y₀:=Y₀)
    (use:=use) (J₂:=J₂) (z₁:=z₁) r₀ pr home away scope delta term ok lim mode pay mf
  intro q eq x lt
  obtain ⟨P,hn,hc,h,t,k⟩ := env.witness ((ENNReal.rpow_inv_lt_iff hp).mpr lt)
  obtain ⟨l,m,time,hard⟩ := sector P hn hc _ t
  refine ⟨P,hn,hc,?_,m,?_,hard,?_⟩
  · rwa [←fx p₀ q eq]
  · rw [lim.length]
    exact time
  have w₁ := (ENNReal.rpow_inv_lt_iff hp).mp k
  rw [split_price h.real dis l,mul_right_comm,ENNReal.mul_rpow_of_nonneg _ _ hp.le] at w₁
  exact w₁.le.trans (mul_le_mul_left (inner q eq P hn hc h t) _)

end
end CoulombR12.Restriction
