import CoulombR12.IntervalChord.Theorem
import CoulombR12.RepeatCost.Theorem
import CoulombR12.VelocityCost.Theorem

/-! The physical stopping event splits into the velocity, return and interval tests with every listed scale included. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PhysicalCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Passages Passages.Angles
open Coordinates.Range (Scene Order Branch)
open TreeVolume (Ed Times label scene putTimes put_eq put_out buffer Orientation Related point)
open Volume (paired tagged Realizes laws)
open Measured (Data Ready times points)
open Seeds (internal read graphOf Inner)
open SingleAnchor (Limit)
open FirstEquality (power power_plus power_le)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels Density.move
variable {n k b : ℕ} {a M d Z D v σ ε η χ β τ : ℝ} {w : Coordinates.Range}
    {P Q : GroupSystem n} {A : Graph.Settings} {Λ : Finset ℝ} {H : Full n}
    {x y z : H.verts} {F : FlowData a σ} {cal : Calibration F.base} {J₁ : Set PhasePoint}
    {o : Bool} {a₀ : Specification.Route w H} {j : Ed a₀.q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {v₁ v₂ : Times a₀.q} {y₁ y₂ : Phases (Ed a₀.q) × PhasePoint}
    {L : Volume.Shell a₀.q} {z₁ z₂ : PhasePoint}
    {ρ s t : ℝ} {i l : Fin n} {C : ℝ}
open Returns (Weights Threshold returnCondition)
open Comparison (monitor)
open Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {m r M₀ : ℕ} {c d₁ D₁ θ : ℝ} {X : Set (State n)}

variable {Y : ∀ n, State n → Prop} {w₁ : ℕ → Monitor.Targets}
    {f g : ∀ {n : ℕ} {X : Set (State n)}, Observation F w A D Z Λ (w₁ n) β X → X → Prop}

lemma sub (p : Charge F w A D Z Λ w₁ β Y f)
    (h : ∀ {n : ℕ} {X : Set (State n)} (o : Observation F w A D Z Λ (w₁ n) β X),
      ∀ x : X, g o x → f o x) :
    Charge F w A D Z Λ w₁ β Y g := by
  obtain ⟨c,d,u⟩ := p
  refine ⟨c,d,?_⟩
  filter_upwards [u] with n u X obs e
  exact (measure_mono (Set.image_mono (fun _ m => h obs _ m))).trans (u obs e)

def interval (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (j : ℕ) (x : X) :=
  ∃ i ∈ Finset.range (j+1), IntervalBook.Event obs (Scales.params w i) x

lemma all_levels {j : ℕ}
    (p : ∀ i ≤ j, Charge F w A D Z Λ (monitor F S c d₁ D₁ m) β Y
      (fun obs => IntervalBook.Event obs (Scales.params w i))) :
    Charge F w A D Z Λ (monitor F S c d₁ D₁ m) β Y (fun obs => interval obs j) := by
  induction j with
  | zero =>
    refine sub (p 0 le_rfl) ?_
    rintro n X o x ⟨i,m,h⟩
    have : i = 0 := by simpa using m
    exact this ▸ h
  | succ j ih =>
    have q := ih (fun i h => p i (h.trans (Nat.le_succ _)))
    refine sub (q.add (p (j+1) le_rfl)) ?_
    rintro n X o x ⟨i,m,h⟩
    rw [Finset.range_add_one] at m
    rcases Finset.mem_insert.mp m with rfl|z
    · exact .inr h
    exact .inl ⟨_,z,h⟩

lemma split (obs : Observation F w A D Z Λ (monitor F S c d₁ D₁ m n) β X)
    (x : X) (h : obs.physical x) :
    (VelocityCost.Occurs obs x ∨ RepeatCost.Event obs x) ∨ interval obs (w.g+1) x := by
  obtain ⟨i,m,u|u⟩ := h
  · obtain ⟨e,f,a,v|v|v⟩ := u
    · exact .inl (.inl ⟨e,f,a,.inl v⟩)
    · exact .inl (.inr ⟨e,f,a,v⟩)
    exact .inl (.inl ⟨e,f,a,.inr v⟩)
  exact .inr ⟨i,m,u⟩

end
end CoulombR12.PhysicalCost
