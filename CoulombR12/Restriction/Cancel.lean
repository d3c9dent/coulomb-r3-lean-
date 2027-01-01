import CoulombR12.Restriction.Local

/-! R12 eq:localmajor. Exact cancellation on each history before passing to any upper envelope. -/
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
    (plan : Plan F A q₀ m u U α root D₀ S J₂ ask)
    (major : Majorant F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o u U Y₀ α root use L ask f D₀ h)

def inverse (B : VlasovBackground) (A : Graph.Settings) (q : Branch H)
    (D₀ : Finset (Ed q)) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∏ j ∈ D₀, ENNReal.ofReal (Graph.total B A (edge H hn hc j.val) P.t₁)⁻¹

def corrected (B : VlasovBackground) (A : Graph.Settings) (q : Branch H)
    (U : Set (Sym2 (Fin n))) (D₀ : Finset (Ed q)) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :=
  ∏ j ∈ D₀, if tagged U q j
    then ENNReal.ofReal (Graph.budget B A.ψ (edge H hn hc j.val))⁻¹
    else ENNReal.ofReal (Marks.weight (edge H hn hc j.val) B.T A.Tbar A.A)⁻¹

lemma cancel (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (D₀ : Finset (Ed q₀)) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    totalPrice F.base A q₀ U D₀ hn hc * inverse F.base A q₀ D₀ hn hc =
      corrected F.base A q₀ U D₀ hn hc := by
  rw [totalPrice,inverse,corrected,←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  obtain ⟨_,_,_,a,_⟩ := r.pay
  have t := a.data.setup.total_pos F.base A (edge H hn hc j.val) ⟨a.data.date.le,le_rfl⟩
  have l := a.data.setup.ratio_lb F.base A (edge H hn hc j.val) ⟨a.data.date.le,le_rfl⟩
  by_cases tag : tagged U q₀ j
  · rw [weakPrice,ite_eq_left tag,one_mul,ite_eq_left tag,Graph.total,
      ite_eq_left ((r.tags hn hc j).mp tag)]
  have neg := mt (r.tags hn hc j).mpr tag
  rw [weakPrice,ite_eq_right tag,ite_eq_right tag,←ENNReal.ofReal_mul (zero_le_one.trans l)]
  rw [Graph.total,ite_eq_right neg] at t ⊢
  rw [Graph.ratio,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ t.ne',one_mul,
    a.data.setup.real_end]

lemma cancel_weight (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    {B₀ : ℝ≥0∞} (le : f (history P 0,v₁) ≤ inverse F.base A q₀ D₀ hn hc * B₀) :
    totalPrice F.base A q₀ U D₀ hn hc * f (history P 0,v₁) ≤
      corrected F.base A q₀ U D₀ hn hc * B₀ := by
  rw [←cancel r, mul_assoc]
  exact mul_le_mul_right le _

end
end CoulombR12.Restriction
