import CoulombR12.Returns.Selected
import CoulombR12.Fan.Uniform

/-! Proposition p:fan under the original i.i.d. law, simultaneously for all checked prefixes. The Borel event is chosen before observing the prefix. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

open Passages CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x₀ : Free n} {W₀ : Monitor.Targets}
    {Z₀' : ℝ} {Λ : Finset ℝ} {u₀ : Graph.Settings} {r₁ : Coordinates.Range}

open Sync
variable {e₀ : LocalEdge P}

open CoulombR3.Section3.Stop (Decay)
variable {w₁ : Weights} {S : Threshold w₁ (Initial.law F.extended)}
    {w₀ : ℕ → Monitor.Targets} {J₀ : ℕ → Set PhasePoint}

def AllPrefixes (F : FlowData a T) (u : Graph.Settings) (cs : ℝ) (W : Monitor.Targets)
    (M : ℕ) (y : Sample n) :=
  ∀ (s : y ∈ Particles.safe 0) (P : GroupSystem n), Checked F W ⟨y,s⟩ P →
    bulkArmCondition P T u.A ⌊probeLog n⌋₊ cs → Trees F u P y →
    Few F u y P M

theorem Uniform.event {M : ℕ} (q : Uniform F M)
    (v : Layers F S c) (h : returnCondition w₁ F.toDensity) (t : TargetClass F (F.c₀+3*c) D k)
    (p : Initial.fineMark u₀.ψ) (dp : 0 < d) (l : d ≤ sepLag F) (bp : 0 < b) :
    High F.extended (fun n => AllPrefixes F u₀ b (monitors F S c d D k n) M) := by
  obtain ⟨U,i,w⟩ := Initial.regions F S h v.cp v.buf
  have z := Initial.launch_law F u₀ p h S v.cp v.buf U i w
  refine (((q u₀ b p bp d dp l S c v h t).both z).both
    ((Initial.regular_high F.extended).both (Initial.separation F.extended))).mono ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn y r s P o
  have eq : Start.snap P = y := o.orbit.input
  exact r.1.1 s P o r.2.1.1 (r.2.2.basic (by exact_mod_cast hn))
    (eq ▸ (r.1.2 P P.t₁ o.orbit).only)

theorem proposition_fan (F : FlowData a T) (h : Admissible w₁ F.toDensity) :
    ∃ (M : ℕ) (S : Threshold w₁ (Initial.law F.extended)) (c D₀ : ℝ) (m : ℕ),
      Layers F S c ∧ TargetClass F (F.c₀+3*c) D₀ m ∧
      ∀ (u : Graph.Settings) (cs d D : ℝ) (k : ℕ), Initial.fineMark u.ψ → 0 < cs →
        0 < d → d ≤ sepLag F → D₀ ≤ D → m ≤ k →
        ∃ E : ∀ n, Set (Sample n), (∀ n, MeasurableSet (E n)) ∧
          High F.extended (fun n y => y ∈ E n) ∧
          ∀ n y, y ∈ E n → AllPrefixes F u cs (monitors F S c d D k n) M y := by
  let S := Initial.threshold_of F w₁ h.mass
  obtain ⟨M,a⟩ := uniform F
  obtain ⟨c,v⟩ := layers F S
  obtain ⟨D₀,m,t⟩ := targets F (F.c₀+3*c)
  refine ⟨M,S,c,D₀,m,v,t,?_⟩
  intro u cs d D k p cp dp l b r
  have g := a.event (u₀:=u) v h.returns (t.more b r) p dp l cp
  exact ⟨_,fun _ => High.dom_meas,g.full,fun _ _ e => High.valid e⟩

end
end CoulombR12.Fan
