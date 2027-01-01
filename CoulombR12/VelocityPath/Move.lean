import CoulombR12.VelocityPath.Bound

/-! Smooth flight on the full stopped interval and backward transport of a near encounter to time zero. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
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
open SimpleGraph Binned
open VelocityTest (radExp Row)
open Restoration (R Rp single one_cont edgeX)
open Restore (Actual unpaid)
variable {e f : LocalEdge B} {Q h η : ℝ} {J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

def errorFee (F : FlowData a T) (w : Coordinates.Range) :=
  charge w * Real.exp (Restore.rate F.base)
lemma fee_pos (F : FlowData a T) (w : Coordinates.Range) : 0 < errorFee F w :=
  mul_pos (cp _) (Real.exp_pos _)

def Smooth (F : FlowData a T) (w : Coordinates.Range) (B : GroupSystem n)
    (i : Fin n) (r : ℝ) :=
  ∀ t ∈ Icc 0 B.t₁,
    dist (history B t i) (F.toDensity.move 0 t (history B 0 i)) ≤ errorFee F w * r

lemma smooth (act : Actual F.base B) (bd : Controlled F w A ρ B) (m : 0 ≤ M)
    (l : ∀ j, i ≠ j → bulkWeight B T A.A i j ≤ (n:ℝ)^M) :
    Smooth F w B i ((n:ℝ)^radExp M ρ) := by
  intro s hs
  have b := Successive.flight act (bd i M m l) (history B 0 i) hs
  rw [sub_self,norm_zero,zero_add] at b
  rw [dist_eq_norm,←Initial.reference F ⟨hs.1,hs.2.trans act.stop⟩,errorFee]
  exact b.trans_eq (by ring)

variable {z z' : PhasePoint}
lemma invert (F : FlowData a T) (ht : t ∈ Icc 0 T) :
    dist z z' ≤ growth F.toDensity *
      dist (F.toDensity.move 0 t z) (F.toDensity.move 0 t z') := by
  have g := (F.toDensity.move_lipschitz ht F.origin).dist_le_mul
    (F.toDensity.move 0 t z) (F.toDensity.move 0 t z')
  rw [F.toDensity.inverse_move F.origin ht z,F.toDensity.inverse_move F.origin ht z'] at g
  exact g

def radius (F : FlowData a T) (w : Coordinates.Range) :=
  growth F.toDensity * (Binned.width w F + 2 * errorFee F w)
lemma radius_pos (F : FlowData a T) (w : Coordinates.Range) : 0 < radius F w :=
  mul_pos (growth_pos _) (by linarith only [width_one w F,fee_pos F w])

lemma approach (act : Actual F.base B) (l : Smooth F w B e.left r)
    (u : Smooth F w B e.right r) (near : Near w F e Q) (b : Q ≤ r) :
    dist (history B 0 e.left) (history B 0 e.right) ≤ radius F w * r := by
  obtain ⟨_,t,ht,g⟩ := near
  rw [radius,mul_assoc]
  refine (invert F ⟨ht.1,ht.2.trans act.stop⟩).trans
    (mul_le_mul_of_nonneg_left ?_ (growth_pos _).le)
  rw [←dist_eq_norm] at g
  have c := g.trans (mul_le_mul_of_nonneg_left b (zero_le_one.trans (width_one w F)))
  refine (dist_triangle _ (history B t e.left) _).trans ?_
  rw [dist_comm _ (history B t e.left)]
  refine (add_le_add (l t ht)
    ((dist_triangle _ (history B t e.right) _).trans (add_le_add c (u t ht)))).trans_eq ?_
  ring

end
end CoulombR12.VelocityPath
