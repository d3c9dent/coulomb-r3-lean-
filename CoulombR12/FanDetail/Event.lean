import CoulombR12.FanDetail.Trees

/-! Borel event uniform in the physical prefix, including s = 0. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FanDetail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Fan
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

set_option maxHeartbeats 1300000

def valid (F : FlowData a T) (u : Graph.Settings) (cs : ℝ) (W : Monitor.Targets)
    (M : ℕ) (y : Sample n) :=
  ∀ (s : y ∈ Particles.safe 0) (P : GroupSystem n), Checked F W ⟨y,s⟩ P →
    ∀ Λ : Finset ℝ, Marks.prior (Initial.background F) P u.Tbar u.A u.ψ u.ε Λ →
      bulkArmCondition P T u.A ⌊probeLog n⌋₊ cs → bound F u P → Few F u y P M

/-- Proposition p:fan, with just one extended tree bound. The path
bound is chosen before the weight normalization and the arm constant. -/
theorem proposition_fan (F : FlowData a T) (h : Admissible w₁ F.toDensity) :
    ∃ (M : ℕ) (S : Threshold w₁ (Initial.law F.extended)) (c D₀ : ℝ) (m : ℕ),
      Layers F S c ∧ TargetClass F (F.c₀+3*c) D₀ m ∧
      ∀ (u : Graph.Settings) (cs d D : ℝ) (k : ℕ), Initial.fineMark u.ψ → 0 < cs →
        0 < d → d ≤ sepLag F → D₀ ≤ D → m ≤ k →
        ∃ E : ∀ n, Set (Sample n), (∀ n, MeasurableSet (E n)) ∧
          High F.extended (fun n y => y ∈ E n) ∧
          ∀ n y, y ∈ E n → valid F u cs (monitors F S c d D k n) M y := by
  obtain ⟨M,S,c,D₀,m,v,t,p⟩ := Fan.proposition_fan F h
  refine ⟨M,S,c,D₀,m,v,t,?_⟩
  intro u cs d D k f x q l i j
  obtain ⟨E,_,b,o⟩ := p u cs d D k f x q l i j
  obtain ⟨U,r,w⟩ := Initial.regions F S h.returns v.cp v.buf
  have z := Initial.launch_law F u f h.returns S v.cp v.buf U r w
  have g : High F.extended (fun n => valid F u cs (monitors F S c d D k n) M) := by
    apply (b.both z).mono
    filter_upwards with n y e s P a Λ before arms tree
    have L := e.2 P P.t₁ a.orbit
    exact o n y e.1 s P a arms (trees_of_bound L before a.orbit tree)
  exact ⟨_,fun _ => High.dom_meas,g.full,fun _ _ e => High.valid e⟩

end
end CoulombR12.FanDetail
