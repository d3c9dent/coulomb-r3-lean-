import CoulombR12.Measured.Start

/-! One fixed tolerance multiplier shared by the speed, flight and incidence estimates. -/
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

open Successive (factor swing freeze)
open TreeVolume (spanR boundsR)

def size (w : Coordinates.Range) (cal : Calibration B) :=
  spanR B w.β * cal.Cq * 2 + 4

lemma size_lo (w : Coordinates.Range) (cal : Calibration B) : 1 ≤ size w cal := by
  unfold size
  have h := one_le_mul_of_one_le_of_one_le (boundsR B w.β).1 cal.cq
  linarith

lemma size_eq (w : Coordinates.Range) (cal : Calibration B) (Q : ℝ) :
    size w cal * Q = Volume.radius w cal Q + 4*Q := by
  unfold size Volume.radius
  ring

def flight (w : Coordinates.Range) (B : VlasovBackground) :=
  factor w * Real.exp (Restore.rate B)
def inverse (w : Coordinates.Range) (F : FlowData a σ) (C₀ : ℝ) :=
  growth F.toDensity * (flight w F.base + freeze w F.base 8 (2*C₀) + 2)
def multiplier (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ : ℝ) :=
  max (max (size w cal) (cal.C*(1+M)+2))
      (max (swing w F.base 8 (2*C₀)) (inverse w F C₀))

lemma lower (w : Coordinates.Range) (cal : Calibration F.base) (M C₀ : ℝ) :
    1 ≤ multiplier w F cal M C₀ :=
  (size_lo w cal).trans ((le_max_left ..).trans (le_max_left ..))

def tolerance (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ N v Q : ℝ) :=
  multiplier w F cal M C₀ * cost A N v Q

variable (sc : Budget w A N v q₁)
include sc

lemma toll {c : ℝ} (r : c ≤ multiplier w F cal₀ M C₀) :
    c * cost A N v q₁ ≤ tolerance w F cal₀ A M C₀ N v q₁ :=
  mul_le_mul_of_nonneg_right r sc.positive.le

lemma basic (cal : Calibration F.base) (M C₀ : ℝ) :
    cost A N v q₁ ≤ tolerance w F cal A M C₀ N v q₁ :=
  le_mul_of_one_le_left sc.positive.le (lower w cal M C₀)

lemma room (cal : Calibration F.base) (M C₀ : ℝ) :
    Marks.wide N A.ψ q₁ ≤ tolerance w F cal A M C₀ N v q₁ := by
  apply (sc.mono _).trans (basic sc cal M C₀)
  unfold Cuts.exponent
  linarith only [sc.min,A.pp,Volume.top_pos w]

lemma central (cal : Calibration F.base) (M C₀ : ℝ) (mp : 0 ≤ M) :
    cal.C*(1+M) * radius N q₁ + 2*boxScaleP0 N v ≤ tolerance w F cal A M C₀ N v q₁ := by
  have b : radius N q₁ ≤ cost A N v q₁ := by
    simpa only [Marks.wide,Real.rpow_zero,mul_one] using sc.mono (x:=0)
      (by linarith only [sc.min,Cuts.ep A,Volume.top_pos w])
  have m := mul_le_mul_of_nonneg_left b (by positivity [cal.Cp] : 0 ≤ cal.C*(1+M))
  have k := toll (F:=F) (cal₀:=cal) (M:=M) (C₀:=C₀) sc
    (c:=cal.C*(1+M)+2) ((le_max_right ..).trans (le_max_left ..))
  linarith only [m,k,sc.start]

lemma slower (cal : Calibration F.base) (M C₀ : ℝ) (q : q₁ ≤ Marks.cutoff N A.ψ) :
    size w cal * q₁ ≤ tolerance w F cal A M C₀ N v q₁ := by
  apply le_trans _ (toll sc (c:=size w cal) ((le_max_left ..).trans (le_max_left ..)))
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (size_lo w cal))
  apply (MarkPins.slow sc.large sc.pos q).trans (sc.mono _)
  unfold Cuts.exponent
  linarith only [sc.min,A.pp,Volume.top_pos w]

end
end CoulombR12.Measured
