import CoulombR12.ChordFlight.Light

/-! Transport through a fixed reading needs a free child. Its parent may be one end of the interacting anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ChordFlight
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
open Restoration (R Rp err distE)
open Restore (untouched Actual restFee)
open VelocityPath (Smooth errorFee gap)
open IntervalRemaining (Sparse)
open VelocityTest (code)
open Specification (Core)
variable {h : Anchor.Mount a₀} {u₀ u₁ : a₀.J.verts}

open VelocityPath (peak lift peak_id lift_id adjacent forward invert)
open Returns (growth growth_pos growth_one)

def fee (F : FlowData a σ) (w : Coordinates.Range) (C : ℝ) : ℕ → ℝ
  | 0 => |C|
  | k+1 => peak F w (lift F w (fee F w C k))

lemma fee_nn (F : FlowData a σ) (w : Coordinates.Range) (C : ℝ) (k : ℕ) :
    0 ≤ fee F w C k := by
  induction k with
  | zero => exact abs_nonneg _
  | succ k ih =>
    have a := ih.trans (lift_id F w ih)
    exact a.trans (peak_id F w a)

lemma fee_mono (F : FlowData a σ) (w : Coordinates.Range) (C : ℝ) : Monotone (fee F w C) :=
  monotone_nat_of_le_succ fun k =>
    let u := fee_nn F w C k
    (lift_id F w u).trans (peak_id F w (u.trans (lift_id F w u)))

def Near (P Q : GroupSystem n) (i : Fin n) (Y : ℝ) :=
  ∀ t ∈ common P Q, gap P Q t i ≤ Y

lemma Near.mono {c d : ℝ} (f : Near P Q i c) (a : c ≤ d) : Near P Q i d :=
  fun _ g => (f _ g).trans a

lemma to_near {Y : ℝ} (f : Restoration.Stays P Q i Y) : Near P Q i Y := by
  intro t k
  rw [VelocityPath.gap,dist_eq_norm,Prod.norm_def]
  exact (max_le (le_add_of_nonneg_right (norm_nonneg (Restoration.dv P Q i t)))
    (le_add_of_nonneg_left (norm_nonneg (Restoration.dx P Q i t)))).trans (f t k)

lemma relay {r : ℝ} (stop : P.t₁ ≤ σ)
    (p : Smooth F w P i r) (q : Smooth F w Q i r)
    (parent : Near P Q l (C*r)) (a : t ∈ common P Q)
    (m : distE P Q l i t ≤ 8*r) (cp : 0 ≤ C) (rp : 0 ≤ r) :
    Near P Q i (peak F w (lift F w C)*r) := by
  have a₁ : t ∈ Icc 0 P.t₁ := ⟨a.1,(le_min_iff.mp a.2).1⟩
  have a₂ : t ∈ Icc 0 Q.t₁ := ⟨a.1,(le_min_iff.mp a.2).2⟩
  have g := adjacent.trans (add_le_add ((parent _ a).trans
    (mul_le_mul_of_nonneg_right (peak_id F w cp) rp)) m)
  have b : gap P Q 0 i ≤ lift F w C*r := by
    have u := p _ a₁
    rw [dist_comm] at u
    rw [lift,mul_assoc]
    refine (invert F ⟨a.1,a₁.2.trans stop⟩).trans (mul_le_mul_of_nonneg_left ?_ (growth_pos _).le)
    exact (dist_triangle _ _ _).trans ((add_le_add u
      ((dist_triangle _ _ _).trans (add_le_add g (q _ a₂)))).trans_eq (by ring))
  intro u hu
  exact forward p q ⟨hu.1,(le_min_iff.mp hu.2).1.trans stop⟩
    ⟨hu.1,(le_min_iff.mp hu.2).1⟩ ⟨hu.1,(le_min_iff.mp hu.2).2⟩ b

end
end CoulombR12.ChordFlight
