import CoulombR12.Measured.Cover
import CoulombR12.MarkCharges.Cylinder
import CoulombR12.MarkCharges.Split

/-! Both pre-inverse prices for the actual cover of a frozen parent. The positive and negative time terms stay separate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3
namespace CoulombR12.MarkConditional
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2 Measured
set_option synthInstance.maxSize 8192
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

variable (r₀ : Ready F w cal₀ A Λ d M ε D Z v C₀ k b n J₁)
    (a₁ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₁ y₁ P hn hc)
    (a₂ : Data F w cal₀ A Λ β d M ε D Z v k b i J₁ q₀ m o t₀ U Y₀ α root use L v₂ y₂ Q hn hc')
    (tag : tagged U q₀ j₁)

variable (pr : Proper q₀.order) (move : Moved q₀ U v₁ v₂)
    (comp : Comparison w F.base A P Q (α.father j₁) 8 (2*C₀) v (L.speed j₁))

def bound (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (A : Graph.Settings) (M C₀ v : ℝ) (L : Volume.Shell q₀) (j : Ed q₀) :=
  let N := (n:ℝ)
  let Q := L.speed j
  let P := Passages.radius N Q * N^(3*Cuts.exponent A + 5*v)
  let R := Measured.size w cal
  let θ := Graph.inflation F.base A.ψ
  if paired q₀ j then ENNReal.ofReal (N^(1+θ)/Q) *
    ENNReal.ofReal (MarkCharges.blockPrice F (multiplier w F cal M C₀) R P Q n)
  else ENNReal.ofReal ((4*A.A/cal.lower)*Real.log N*N^θ) *
    (ENNReal.ofReal (Volume.constant w F.base A * Real.log N ^ 3) *
     ENNReal.ofReal (MarkCharges.separatePrice F A R M P Q n))

include r₀ a₂ tag in
theorem price :
    Volume.laws w cal₀ A v L U j₁ (Measured.cover F w cal₀ A M C₀ v J₁ i α t₀ U Y₀ L v₂ Q j₁)
      ≤ bound w F cal₀ A M C₀ v L j₁ := by
  have sc := Data.scale r₀.toFrame a₂ tag
  have h := r₀.safe _ (a₂.initial (α.father j₁))
  have np := zero_lt_one.trans_le sc.large
  have ok := r₀.fit _ sc.top
  have vp := (Volume.top_pos w).le.trans r₀.lo
  have z := MarkCharges.price_pos A sc.large vp sc.pos
  have cp := zero_lt_one.trans_le (Measured.lower w cal₀ M C₀)
  have rp := Measured.size_lo w cal₀
  simp only [Measured.cover,bound]
  split
  next p =>
    have a := Data.anchor_in a₂ j₁
    have u : anchor α i v₂ t₀ U Y₀ j₁ ∈ Icc 0 σ := ⟨a.1,a.2.trans a₂.real.ends⟩
    have b := MarkCharges.phase h u cp rp sc.pos z.1 ok
    have d := Measured.packed w cal₀ A v L U j₁ p
      (MarkPins.block F J₁ (tolerance w F cal₀ A M C₀ n v (L.speed j₁))
        (Measured.size w cal₀*L.speed j₁) (anchor α i v₂ t₀ U Y₀ j₁) (history Q 0 (α.father j₁)))
    rw [MarkMeasures.block_price np] at d
    exact d.trans (mul_le_mul_right b _)
  next o =>
    have y := r₀.fees.control q₀ vp r₀.hi j₁
    have b := MarkCharges.split_bound (A:=A) y (Volume.extent_pos w F.base) h np sc.pos
      (zero_le_one.trans r₀.M₁) (zero_lt_one.trans_le rp) z.2 (mul_pos cp z.1) ok
    rw [Volume.price_eq _ _ _ _ _ _ _ o,ite_eq_left tag,smul_apply,smul_eq_mul]
    have n₃ : 3 ≤ (n:ℝ) := by exact_mod_cast hn
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (Measured.separate_le cal₀ A n₃ (Data.height r₀.toFrame a₂ tag o).2)) b

end
end CoulombR12.MarkConditional
