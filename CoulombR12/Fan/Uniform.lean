import CoulombR12.Fan.Monitor

/-! The fan constant is chosen using only the exponent of the endpoint directory. In particular it is uniform in the factor A and the incident arm bound. -/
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

def Uniform (F : FlowData a T) (M : ℕ) :=
  ∀ (u : Graph.Settings) (cs : ℝ), Initial.fineMark u.ψ → 0 < cs →
  ∀ (d : ℝ), 0 < d → d ≤ sepLag F → ∀ {w₁ : Weights}
    (S : Threshold w₁ (Initial.law F.extended)) (c : ℝ), Layers F S c →
    returnCondition w₁ F.toDensity →
  ∀ {D : ℝ} {k : ℕ}, TargetClass F (F.c₀+3*c) D k →
    High F.extended (fun n => Guaranteed F u cs (monitors F S c d D k n) M)

theorem uniform (F : FlowData a T) : ∃ M, Uniform F M := by
  let B := F.extended
  obtain ⟨D₀,C,_,t⟩ := atlas B
  obtain ⟨cp,bp,b⟩ := Initial.probe_law B β₀ γ₀_pos (by norm_num [γ₀])
  refine ⟨bound C,?_⟩
  intro u cs p sp d dp l w₁ S c v h D k tg
  let targets := monitors F S c d D k
  obtain ⟨J,j,a⟩ := Initial.regions F S h v.cp v.buf
  have g : High B (fun n y => (∀ i, y i ∈ J n) → Probe B cp y →
        Guaranteed F u cs (targets n) (bound C) y) := by
    apply High.realBound (Decay.unit (show (0:ℝ)<2 by norm_num))
    filter_upwards [t u.A cs cp u.ap sp bp,inputs p dp l j,buffered v tg d j,
      directory F (speedCap B) d u.ψ C,
      ready F (speedCap B) D₀ (le_max_right ..) (cap_nn B) dp,eventually_gt_atTop (1:ℕ)]
      with n e x y r i nt
    obtain ⟨m,f,z,q,j'⟩ := e
    obtain ⟨E,_,fee,ex⟩ := r x m f z
    refine le_trans (measureReal_mono ?_) fee
    intro a w
    by_contra bad
    exact w fun h₁ h₂ => packing (by exact_mod_cast nt) i y h₁ h₂ q j' (ex a bad)
  exact ((a.both b).both g).mono (Eventually.of_forall fun n y x => x.2 x.1.1 x.1.2)

theorem stopped (u : Guaranteed F u₀ r₁.C W₀ k x₀.val)
    (h : Monitor.Entry F r₁ u₀ b x₀.val)
    (o : Monitor.Stopped F r₁ u₀ D Z₀' Λ W₀ hn hc x₀)
    (g : r₁.β ≤ β₀/4000) (p : r₁.δ' ≤ r₁.p.deltaStar) (t : Graph.Terminal r₁ D Z₀' n) :
    Few F u₀ x₀.val P k := by
  obtain ⟨_,q,l⟩ := o.endpoint p t
  refine u x₀.property P (checked o) h.start.state h.start.sep ?_ l.arms
    (trees g q o.orbit o.past.tests)
  have eq : CoulombR3.Section3.Start.snap P = x₀.val := o.orbit.input
  exact eq ▸ (h.clear P P.t₁ o.orbit).launch.only

end
end CoulombR12.Fan
