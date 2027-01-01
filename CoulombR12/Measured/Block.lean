import CoulombR12.Measured.Discount
import CoulombR12.Measured.Paired

/-! Cancel the speed divisor and the normalization N against the conditional phase volume. -/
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

open Initial (ud)
open MarkPins (block)

lemma phase (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings)
    (M C₀ v : ℝ) (n₁ : 1 ≤ (n:ℝ)) (qp : 0 < q₁)
    (h : ∃ H H' L D, J₁ ⊆ H ∧ Initial.Parent F H H' L D 1 n z₁)
    (u₀ : u ∈ Icc 0 σ) (fast : (n:ℝ)^(-ud) < q₁ →
      Fast F A n q₁ (tolerance w F cal A M C₀ n v q₁)) :
    volume (block F J₁ (tolerance w F cal A M C₀ n v q₁) (size w cal*q₁) u z₁) ≤
      ENNReal.ofReal (fullFee w F cal M C₀ * (n:ℝ)^(Initial.saved (loss A v)) * q₁) := by
  have np := zero_lt_one.trans_le n₁
  have pp : 0 < tolerance w F cal A M C₀ n v q₁ :=
    mul_pos (zero_lt_one.trans_le (lower w cal M C₀)) (Marks.wide_pos np qp)
  rcases le_or_gt q₁ ((n:ℝ)^(-ud)) with a|a
  · exact (MarkPins.block_ordinary J₁ z₁ u₀ pp
      (mul_pos (zero_lt_one.trans_le (size_lo w cal)) qp)).trans
      (ENNReal.ofReal_le_ofReal (ordinary_price w F cal M C₀ v A np qp a))
  obtain ⟨_,_,_,_,j,b⟩ := h
  have k := fast a
  exact (MarkPins.block_improved u₀ pp (k.gap.trans_le
    (le_mul_of_one_le_left qp.le (size_lo w cal))) j b k.room).trans
    (ENNReal.ofReal_le_ofReal (improved_price w F cal M C₀ v A n₁ a.le))

def saving (N : ℝ) := ENNReal.ofReal (N^(-ud))

def blockExp (B : VlasovBackground) (A : Graph.Settings) (v : ℝ) :=
  1 + Graph.inflation B A.ψ + Initial.saved (loss A v)

theorem block_saving (w : Coordinates.Range) (F : FlowData a σ) (cal : Calibration F.base)
    (M C₀ : ℝ) (h : Tight F.base A v) :
    ∀ᶠ N : ℝ in atTop, fullFee w F cal M C₀ * N ^ blockExp F.base A v ≤ N^(-ud) := by
  have b : blockExp F.base A v < -ud := by
    unfold blockExp Initial.saved
    linarith only [h.inflation,h.power,Initial.ud_pos]
  have t := PinMoment.log_budget b
    (mul_nonneg (sq_nonneg (amp w F cal M C₀)) (Initial.price_nn F (size w cal/4))) 0
  simpa only [fullFee,pow_zero,mul_one] using t

lemma multiply (np : 0 < N) (qp : 0 < q₁)
    (h : C * N^blockExp B A v ≤ N^(-ud)) :
    ENNReal.ofReal (N * Volume.flat B A N q₁) *
      ENNReal.ofReal (C * N ^ Initial.saved (loss A v) * q₁) ≤ saving N := by
  rw [Volume.flat,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (le_of_eq ?_) h
  rw [blockExp,Real.rpow_add np,Real.rpow_add np,Real.rpow_one]
  field_simp

end
end CoulombR12.Measured
