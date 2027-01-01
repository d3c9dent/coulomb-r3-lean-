import CoulombR12.Repeated.Retained
import CoulombR12.Repeated.Near

/-! Transport of an error at an arbitrary physical date with a fixed Kepler force. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CommonPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open Primitive (full price Signal Accurate)
open Unforced (grain)
open TreeVolume (Ed)
open TreeVolume.Kick (shear_gap cast_sub)
open PinMoment (pin)
open Restoration (castPin segment)
open Seeds (internal)
variable {H : Full n} {a₀ : Specification.Route w H}
    {p₀ : PhasePoint} {g : ℝ → R3} {l : ℕ} {U : Set (GroupSystem n)}

def factor (F : FlowData a T) (w : Coordinates.Range) (R : ℝ) :=
  Real.exp (1+F.C) * (2*R+2*(2+2*(bulkK0 w.β:ℝ)))

lemma factor_mono (F : FlowData a T) (w : Coordinates.Range) : Monotone (factor F w) := by
  intro x y h
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0:ℝ) ≤ 2)) _) (Real.exp_pos _).le

lemma factor_id (F : FlowData a T) (w : Coordinates.Range) (rp : 0 ≤ r) :
    r ≤ factor F w r :=
  le_trans (by linarith [Nat.cast_nonneg (α:=ℝ) (bulkK0 w.β)] :
      r ≤ 2*r+2*(2+2*(bulkK0 w.β:ℝ)))
    (le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by linarith [F.pos])))

def Fits (F : FlowData a T) (w : Coordinates.Range) (A : Graph.Settings)
    (C : ℝ) (B : GroupSystem n) (i : Fin n) (g : ℝ → R3) :=
  (∃ (D Z : ℝ) (Λ : Finset ℝ) (w₀ : Targets) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (x : Free n), Stopped F w A D Z Λ w₀ hn hc x) ∧ Accurate full F w A B ∧
      Signal full B a T C A i g

variable (fit : Fits F w A C B i g)
include fit

lemma advance (Y : RoughLeg (Icc (-a) T) F.base.E g)
    (hs : s ∈ Icc 0 B.t₁) (ht : t ∈ Icc 0 B.t₁)
    (d : dist (Primitive.path Y s) (history B s i) ≤ r*grain n) :
    dist (Primitive.path Y t) (history B t i) ≤ factor F w r*grain n := by
  obtain ⟨⟨D,Z,Λ,w₀,hn,hc,x,h⟩,acc,sig⟩ := fit
  rw [dist_comm,dist_eq_norm,Prod.norm_def] at d ⊢
  have e : Primitive.delta (F:=F) B i Y s ≤ 2*(r*grain n) := by
    rw [two_mul]
    exact add_le_add (max_le_iff.mp d).1 (max_le_iff.mp d).2
  have q : |t-s| ≤ 1 := abs_le.mpr (by
    constructor <;>linarith [hs.1,hs.2,ht.1,ht.2,h.first.mem.2,F.hT])
  have u := Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (show 0 ≤ 1+F.C from by linarith [F.pos]) q)
  refine le_trans (b:=Primitive.delta (F:=F) B i Y t)
    (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
    ((Primitive.advance h Y acc sig hs ht).trans ?_)
  rw [factor,mul_assoc,add_mul (2*r) _ (grain n),mul_assoc (2:ℝ) r,
    mul_assoc (2:ℝ) (2+2*(bulkK0 w.β:ℝ))]
  exact mul_le_mul u (add_le_add_left e _) (add_nonneg (Primitive.delta_nn Y)
    (mul_nonneg (by norm_num) (Primitive.cost_nn _ _))) (Real.exp_pos _).le

end
end CoulombR12.CommonPath
