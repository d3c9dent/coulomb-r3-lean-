import CoulombR12.FullMark.Radius

/-! Uniform lower and upper tolerance scales including the slowest shell. -/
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

open Measured (loss Tight)
variable {W₀ : Weights} {S₀ : Threshold W₀ (Initial.law F.extended)} {c₀ : ℝ}

lemma lower (cal : Calibration F.base) (M C₀ : ℝ) (sc : Budget w A N v q₁) :
    N^(-(1:ℝ)) ≤ tol w F cal A M C₀ N v q₁ := by
  apply le_trans _ (lo sc cal M C₀)
  apply le_trans _ (Marks.split (d:=loss A v) (zero_lt_one.trans_le sc.large) sc.pos sc.top)
  apply Real.rpow_le_rpow_of_exponent_le sc.large
  unfold loss
  linarith only [Cuts.ep A,sc.min,Volume.top_pos w]

lemma upper (cal : Calibration F.base) (M C₀ : ℝ) (sc : Budget w A N v q₁)
    (small : Tight F.base A v) (q : N^(-(1/3:ℝ)) ≤ 2*q₁) :
    tol w F cal A M C₀ N v q₁ ≤ amplifier w F cal M C₀ * 2 * N^(-(1/4:ℝ)) := by
  have np := zero_lt_one.trans_le sc.large
  have qp := sc.pos
  unfold tol
  rw [mul_assoc (amplifier w F cal M C₀)]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (amp_lo w F cal M C₀))
  apply le_of_sq_le_sq _ (by positivity)
  change Marks.wide N (loss A v) q₁ ^ 2 ≤ _
  rw [Initial.wide_sq np qp,mul_pow,← Real.rpow_mul_natCast np.le,div_le_iff₀ qp]
  have h := small.power
  unfold Initial.ud at h
  calc
    _ ≤ N^(-(1/4:ℝ)*(↑(2:ℕ):ℝ) + -(1/3:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le sc.large
      push_cast
      linarith
    _ ≤ _ := by
      rw [Real.rpow_add np]
      apply (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ N^(-(1/4:ℝ)*(↑(2:ℕ):ℝ)))).trans
      rw [mul_assoc ((2:ℝ)^2),mul_left_comm ((2:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (by nlinarith : 2*q₁ ≤ 2^2*q₁) (by positivity)

lemma square (cal : Calibration F.base) (M C₀ : ℝ) (np : 0 < N) (qp : 0 < q₁) :
    tol w F cal A M C₀ N v q₁ ^ 2 =
      amplifier w F cal M C₀ ^ 2 * (N^(-1+2*loss A v)/q₁) := by
  rw [tol,mul_pow,Successive.cost,Initial.wide_sq np qp]
  rfl

end
end CoulombR12.FullMark
