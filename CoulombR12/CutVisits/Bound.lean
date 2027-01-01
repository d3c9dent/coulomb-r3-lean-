import CoulombR12.CutControl.Grid

/-! Double visits in the two independent endpoint variables in a bounded layer. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CutVisits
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
open Interior (innerLaw)
open Specification (Route Seat)
open TreeVolume (project pack pre)
open Returns (Force growth growth_pos growth_one)
open CoreForce (Follows)
open KeplerVolume (clock)
open DoubleVisit (ValidPin)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Density.move Force.go
variable {a σ d v r q B : ℝ} {w : Coordinates.Range} {F : FlowData a σ} {n : ℕ}
    {H : Full n} {a₀ : Route w H} {P : GroupSystem n} {V : Fin n → Force σ}
    {x₀ y₀ : H.verts} {j : Ed a₀.q}
    {v₁ : Times a₀.q} {y₁ : Phases (Ed a₀.q) × PhasePoint}
open Restoration (linkAt no_repeat)
open WindowTest (Ring)
open VelocityTest (code)
variable {N i l m : ℕ} {p : Sym2 (Fin n)} {u x y : a₀.J.verts} {a₁ : Ed a₀.q}
open CutPath (Line vertex chord edge)
open OtherLarge (tip foot)
open RootMove (Space recorded Chart DataAt)
open CutWindow (gap Close)
variable {X Y : Fin n → PhasePoint} {g g' : Ed a₀.q → RoughPin}
    {z : PhasePoint × PhasePoint} {f : Chart a₀} {s t c : ℝ} {i₀ l₀ : Fin n}
    {d₀ : Line a₀ N} {b : Space a₀}

open Returns (Weights Threshold Buffered)
open Returns.Chart (visitsTwo Twin multiplier multiplier_pos)
open OrdinaryCost (nearby)
open CutControl (gap₀ Aligned ends Large)
open DoubleVisit (Twice)
variable {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {U : Force σ} {D Q τ p : ℝ} {o : Bool}

def reach (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (τ p Q : ℝ) (U : Force σ) :=
  visitsTwo F.toDensity U (nearby F S τ n) (cell σ F.base.L0) p p Q

def rate (n : ℕ) (τ p Q : ℝ) (U : Force σ) :=
  ENNReal.ofReal ((n:ℝ)^τ * Q^2*p^4*multiplier U p)

structure Bound (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (n : ℕ) (D τ : ℝ) : Prop where
  one : 1 ≤ D
  size : ∀ x ∈ nearby F S τ n, ∀ y ∈ nearby F S τ n, dist x y ≤ D
  volume_le : ∀ U : Force σ, ∀ p Q : ℝ, U.cost ≤ Q → 0 < Q → Q ≤ D →
    (n:ℝ)^(-(1:ℝ)) ≤ p → p ≤ Q → volume (reach F S n τ p Q U) ≤ rate n τ p Q U

theorem bound (F : FlowData a σ) (S : Threshold W (Initial.law F.extended))
    (h : Returns.returnCondition W F.toDensity) (tp : 0 < τ) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, Bound F S n D τ := by
  obtain ⟨c,y,buf⟩ := Returns.layer_buffer S (Initial.initial_compact F) 3
  let R := Comparison.bound F c
  let D := max 1 (2*R)
  have one : 1 ≤ D := le_max_left ..
  have dp := zero_lt_one.trans_le one
  have dl : 0 < cell σ F.base.L0 := (cell_spec F.base.hT F.base.hL0).1
  refine ⟨D,?_⟩
  filter_upwards [Returns.Chart.integrated_two_free h S F.origin.2 dl dp tp zero_lt_one y,
    Flight.room F S y tp 1,eventually_gt_atTop 0] with n a₁ u np
  let K := Comparison.region F S c n 1
  have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n c 1
  have lim (x) (m : x ∈ K) : ‖x‖ ≤ R :=
    ((Comparison.range F S y n 1 (by decide)).bound x m)
  have bk : K ⊆ closedBall (0:PhasePoint) D := by
    intro x m
    exact mem_closedBall_zero_iff.mpr ((lim x m).trans ((by linarith [norm_nonneg x,lim x m] :
      R ≤ 2*R).trans (le_max_right ..)))
  have bf : Buffered S c n K := buf n 1 (by decide)
  have i : nearby F S τ n ⊆ K := by
    rintro z ⟨x,hx,e⟩
    rw [one_mul] at u
    exact S.next_layer (j:=0) (by rw [S.start_layer];exact hx) (e.trans u)
  refine ⟨one,fun x m z k => ?_,?_⟩
  · exact (dist_le_norm_add_norm ..).trans ((add_le_add (lim x (i m)) (lim z (i k))).trans
      ((by ring : R+R = 2*R).le.trans (le_max_right ..)))
  intro U p Q cost qp qu pl pu
  have t := pu.trans (le_mul_of_one_le_left qp.le one)
  obtain ⟨fin,vol⟩ := a₁ K ck bk bf U p p Q cost qp qu
    (lt_of_lt_of_le (by positivity) pl) t pl t
  have m : reach F S n τ p Q U ⊆ visitsTwo F.toDensity U K (cell σ F.base.L0) p p Q :=
    fun _ e => ⟨i e.1,i e.2.1,e.2.2⟩
  refine (measure_mono m).trans ?_
  rw [MeasureTheory.measureReal_def] at vol
  refine (ENNReal.ofReal_toReal fin).symm.le.trans (ENNReal.ofReal_le_ofReal (vol.trans_eq ?_))
  unfold multiplier
  ring

end
end CoulombR12.CutVisits
