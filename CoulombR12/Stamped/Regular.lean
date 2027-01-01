import CoulombR12.Stamped.Fees

/-! Uniform size bound for ordinary rows, with the reciprocal number of bins on every non-bridge row. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Stamped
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

open TreeVolume (stamp bridges)
open Restriction (localCost margin)
open Volume (ordinaryLaw ceiling)
open Counting (feasible prob Tags)
variable {P₁ : ℝ} {n₃ : 3 ≤ (n:ℝ)}

variable (within₀ : Within σ P₁ q₀ ask)
open TreeVolume (infR spanR)

variable (covered : Covers q₀ U D₀ S)

lemma cap_pos (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings) :
    1 ≤ ENNReal.ofReal (ceiling w B A) := ENNReal.one_le_ofReal.mpr (le_max_left ..)

lemma regular (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (p : 3 ≤ (n:ℝ)) (q : Branch H) (j : Ed q) :
    fee w B A q j ≤ if j ∈ Finset.univ.filter (lost q) then ENNReal.ofReal (ceiling w B A)
      else (blockCount n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ceiling w B A) := by
  have b := blockCount_pos p
  have s : unit w B A ≤ ceiling w B A := (le_max_left ..).trans (le_max_right ..)
  simp only [fee,Finset.mem_filter,Finset.mem_univ,true_and]
  split
  · exact le_rfl
  rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr b.le),ENNReal.ofReal_inv_of_pos b,
    ENNReal.ofReal_natCast]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal s) _

lemma inflation (w : Coordinates.Range) (B : VlasovBackground) (A : Graph.Settings)
    (p : 3 ≤ (n:ℝ)) (l : 1 ≤ L₀) :
    Inflate.price n L₀ ≤ (blockCount n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (ceiling w B A) := by
  have b := blockCount_pos p
  have d : 1/(L₀*blockCount n) ≤ (blockCount n : ℝ)⁻¹ := by
    rw [←one_div]
    exact one_div_le_one_div_of_le b (le_mul_of_one_le_left b.le l)
  exact (ENNReal.ofReal_le_ofReal d).trans (by
    rw [ENNReal.ofReal_inv_of_pos b,ENNReal.ofReal_natCast]
    exact le_mul_of_one_le_right' (cap_pos w B A))

lemma small (p : 3 ≤ (n:ℝ)) (l : 1 ≤ L₀) : Inflate.price n L₀ ≤ 1 := by
  apply ENNReal.ofReal_le_one.mpr
  have y : 1 ≤ (blockCount n:ℝ) := by
    have m : 0 < blockCount n := by exact_mod_cast blockCount_pos p
    exact_mod_cast (show 1 ≤ blockCount n from m)
  exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le l y)

include prep covered in
lemma ordinary (no : ∀ j, paired q₀ j → tagged U q₀ j)
    (j : Ed q₀) (out : j ∈ D₀ᶜ \ S) :
    laws w cal₀ A v L U j univ ≤ ENNReal.ofReal (ceiling w F.base A) := by
  have h := not_marked covered out
  rw [Volume.price_eq _ _ _ _ _ _ _ (mt (no j) h),ite_eq_right h,one_smul]
  exact (Unmarked.control prep j).mass

end
end CoulombR12.Stamped
