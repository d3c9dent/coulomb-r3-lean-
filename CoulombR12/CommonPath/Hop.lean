import CoulombR12.CommonPath.Curve

/-! One fixed relative phase extends the common flight to its neighbour. -/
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

def Relative (U : Set (GroupSystem n)) (i j : Fin n) :=
  ∃ (s : ℝ) (z : PhasePoint), ∀ B ∈ U, s ∈ Icc 0 B.t₁ ∧
    dist z (history B s j - history B s i) ≤ 4*grain n

def unshear (s : ℝ) (p : PhasePoint) : PhasePoint :=
  (p.1-min s 0 • p.2,p.2)

lemma unshear_le (hs : -1 ≤ s)
    (d : ‖p₀-segment B j i s‖ ≤ 2*grain n) :
    dist (unshear s p₀) (history B (pin s) j - history B (pin s) i) ≤ 4*grain n := by
  have h : castPin s (unshear s p₀) = p₀ := by simp [castPin,unshear]
  rw [dist_eq_norm]
  refine (shear_gap s _ _ hs).trans ?_
  rw [h]
  exact (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma hop (nonempty : U.Nonempty) (sh : Shared F w A C U j)
    (rel : Relative U i j) {X : ℝ → PhasePoint} (m : Tracks U i r X) :
    ∃ Y, Tracks U j (factor F w (r+4)) Y := by
  obtain ⟨s,z,e⟩ := rel
  refine common (p₀:=X s + z) nonempty sh (fun B b => (e B b).1) ?_
  intro B b
  obtain ⟨u,g⟩ := e B b
  have a := dist_add_add_le (X s) z (history B s i) (history B s j-history B s i)
  rw [add_sub_cancel] at a
  rw [add_mul]
  exact a.trans (add_le_add (m.2 _ b _ u) g)

def step (F : FlowData a T) (w : Coordinates.Range) : ℕ → ℝ
  | 0 => factor F w 1
  | l+1 => factor F w (step F w l+4)

lemma step_big (F : FlowData a T) (w : Coordinates.Range) (l : ℕ) : 1 ≤ step F w l := by
  induction l with
  | zero => exact factor_id F w zero_le_one
  | succ k ih =>
    rw [step]
    exact le_trans (by linarith : 1 ≤ step F w k + 4) (factor_id F w (by linarith))

lemma step_mono (F : FlowData a T) (w : Coordinates.Range) : Monotone (step F w) :=
  monotone_nat_of_le_succ fun k => le_trans (by linarith : step F w k ≤ step F w k+4)
    (factor_id F w (by linarith [step_big F w k]))

end
end CoulombR12.CommonPath
