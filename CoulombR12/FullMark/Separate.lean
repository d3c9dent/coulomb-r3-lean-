import CoulombR12.FullMark.Echo

/-! Zero spatial offset and the velocity of a possibly sheared separate mark. -/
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

variable (r₀ : Frame F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)
variable (ball : z₁ ∈ closedBall (history P 0 (α.father j₁)) (boxScaleP0 n v))

include r₀ a₁ tag

theorem zero_offset (out : ¬paired q₀ j₁) :
    ‖((0:R3),(y₁.1 j₁).2) - point (H:=H) P (α.child j₁) (α.father j₁) (pin (v₁ j₁))‖ ≤
      tolerance w F cal₀ A M C₀ n v (L.speed j₁) := by
  have sc := Data.scale r₀ a₁ tag
  have b := (Data.impact r₀ a₁ tag out).2
  have e := Data.error a₁ out
  rw [Prod.norm_def] at e ⊢
  have g := Measured.central sc cal₀ M C₀ (zero_le_one.trans r₀.M₁)
  apply le_trans _ g
  have mp := zero_le_one.trans r₀.M₁
  have qp := Marks.radius_pos (zero_lt_one.trans_le sc.large) sc.pos
  have u := boxScaleP0_pos (d:=v) (zero_lt_one.trans_le sc.large)
  apply max_le
  · rw [Prod.fst_sub,zero_sub,norm_neg]
    exact b.trans (le_add_of_nonneg_right (by positivity))
  have i := (le_max_right ..).trans e
  apply le_trans i
  exact le_add_of_nonneg_left (by positivity [cal₀.Cp])

include ball in
theorem separate_test (out : ¬paired q₀ j₁) :
    DatedPin.Separate F J₁ (tol w F cal₀ A M C₀ n v (L.speed j₁)) (L.speed j₁)
      (Measured.size w cal₀) M A.Tbar z₁ (v₁ j₁,y₁.1 j₁) := by
  have sc := Data.scale r₀ a₁ tag
  have t := Data.time a₁ tag out
  have h := witness r₀ a₁ tag ball t.2 (zero_offset r₀ a₁ tag out)
  apply DatedPin.of_echo (y₀:=(v₁ j₁,y₁.1 j₁)) (C:=Measured.size w cal₀) (A:=A.Tbar) (M:=M) h (zero_lt_one.trans_le sc.large) sc.pos (pos sc cal₀ M C₀) t.1 _
    (Data.velocity r₀ a₁ tag out) (slow sc cal₀ M C₀)
    ((Measured.room sc cal₀ M C₀).trans (smaller sc cal₀ M C₀))
  exact le_trans (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (fits_radius sc cal₀ M C₀) (zero_le_one.trans r₀.M₁)) sc.pos.le))
      (Data.impact r₀ a₁ tag out).1

end
end CoulombR12.FullMark
