import CoulombR12.Restriction.Source

/-! Split off the designated edges and remove exactly the uninflated factors. -/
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
open MixedPins (weakPrice totalPrice)
variable {D₀ : Finset (Ed q₀)}

lemma full_price (B : VlasovBackground) (A : Graph.Settings) (q : Branch H)
    (U : Set (Sym2 (Fin n))) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) :
    weak B A q U hn hc = totalPrice B A q U Finset.univ hn hc := by
  simp only [weak,totalPrice,weakPrice,Finset.prod_filter]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  split <;> simp_all only [not_not,↓reduceIte]

lemma neutral (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (hne : ¬Graph.enlarged F.base A (edge H hn hc j₁.val) P.t₁) :
    weakPrice F.base A q₀ U hn hc j₁ = 1 := by
  rw [weakPrice]
  split
  · rfl
  rename_i neg
  have y := mt (r.tags hn hc j₁).mpr neg
  have x := le_of_not_gt (fun e => hne ⟨y,e⟩)
  rw [Graph.total,ite_eq_right y] at x
  obtain ⟨_,_,_,e,_⟩ := r.pay
  have h := e.data.setup.prefix_pos F.base A (edge H hn hc j₁.val) ⟨e.data.date.le,le_rfl⟩
  have b := e.data.setup.ratio_lb F.base A (edge H hn hc j₁.val) ⟨e.data.date.le,le_rfl⟩
  rw [Graph.ratio,le_antisymm (div_le_one h |>.mpr x) b,ENNReal.ofReal_one]

lemma split_price (r : Realizes F w cal₀ A Λ β d M ε D Z k b i q₀ m o v₁ t₀ U Y₀ P)
    (dis : Disjoint D₀ S)
    (loc : ∀ j : Ed q₀, Graph.enlarged F.base A (edge H hn hc j.val) P.t₁ → j ∈ D₀ ∪ S) :
    weak F.base A q₀ U hn hc =
      totalPrice F.base A q₀ U D₀ hn hc * totalPrice F.base A q₀ U S hn hc := by
  rw [full_price,totalPrice,totalPrice,totalPrice,←Finset.prod_union dis]
  exact (Finset.prod_subset (Finset.subset_univ _) (fun j _ h => neutral r (mt (loc j) h))).symm

end
end CoulombR12.Restriction
