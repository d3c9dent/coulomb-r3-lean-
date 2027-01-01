import CoulombR12.Measured.Basic
import CoulombR12.Measured.Anchor

/-! A common anchor and phase-volume reduction for the conditional block integration. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Measured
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

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

open MarkPins (block)
open Volume (laws)

lemma packed (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (v : ℝ)
    (L : Volume.Shell q₀) (U : Set (Sym2 (Fin n))) (j : Ed q₀)
    (pair : paired q₀ j) (E : Set PhasePoint) :
    laws w cal A v L U j (univ ×ˢ E) ≤
      ENNReal.ofReal ((n:ℝ) * Volume.flat B A n (L.speed j)) * volume E := by
  let μ := (Measure.dirac (0:ℝ)).prod (volume : Measure PhasePoint)
  let p := ENNReal.ofReal ((n:ℝ) * Volume.flat B A n (L.speed j))
  have a : μ.withDensity (Volume.packed w cal A n (L.speed j)) ≤ μ.withDensity (fun _ => p) := by
    apply withDensity_mono
    apply Eventually.of_forall
    intro y
    unfold Volume.packed
    split
    · exact le_rfl
    exact bot_le
  unfold laws Volume.law Volume.clock Volume.tariff
  simp only [pair,↓reduceIte]
  apply (a _).trans
  rw [withDensity_const,smul_apply,smul_eq_mul]
  unfold μ
  rw [Measure.prod_prod,measure_univ,one_mul]

variable (comp : Comparison w F.base A P Q (α.father j₁) 8 (2*C₀) v (L.speed j₁))

include r₀ a₁ a₂ tag comp in
lemma paired_mem (pr : Proper q₀.order) (move : Moved q₀ U v₁ v₂) (pair : paired q₀ j₁) :
    y₁.1 j₁ ∈ block F J₁ (tolerance w F cal₀ A M C₀ n v (L.speed j₁))
      (size w cal₀ * L.speed j₁) (anchor α i v₂ t₀ U Y₀ j₁) (history Q 0 (α.father j₁)) := by
  rw [← Data.stable a₁ a₂ pair pr move]
  have sc := Data.scale r₀ a₁ tag
  have h := Data.echo r₀ a₁ tag (Data.anchor_in a₁ j₁) comp
    (by rw [Data.measured a₁ pair,sub_self,norm_zero]
        exact mul_nonneg (by norm_num) (boxScaleP0_pos (zero_lt_one.trans_le sc.large)).le)
  have u := a₁.real.block_bound r₀.bounds a₁.shell a₁.rel j₁ pair
  apply MarkPins.to_block h (zero_lt_one.trans_le sc.large) sc.pos (room sc cal₀ M C₀) _
    (slower sc cal₀ M C₀)
  rw [Prod.norm_def,size_eq]
  exact (max_le u.1 u.2).trans (le_add_of_nonneg_right (by positivity [sc.pos]))

end
end CoulombR12.Measured
