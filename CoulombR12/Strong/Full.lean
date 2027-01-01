import CoulombR12.Strong.Average

/-! A deterministic conclusion on a full-length prefix. The estimates
at the endpoint of that prefix are deduced, not hypothesized. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section3.FirstEquality
namespace CoulombR12.Strong
open Rates
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000
variable {n i j g k b K M₀ r₀ : ℕ} {a T A B₀ b₀ D Z ε η θ d δ δ' ν α β γ c C lam τ : ℝ}
    {B : IntervalBackground} {U : Pins.Calibration} {r : Coordinates.Range}
    {P : GroupSystem n} {y : State n}
variable {t s : ℝ} {i₀ j₀ : Fin n} {M L N : ℝ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0}
    {u : Passages.Graph.Settings} {Λ : Finset ℝ}

def complete (B : IntervalBackground) (r : Coordinates.Range)
    (u : Passages.Graph.Settings) (D Z : ℝ) (Λ : Finset ℝ) (y : State n) :=
  Passages.Graph.Start B.toVlasovBackground r r.c u.ψ (trial B n) y ∧
  ∃ P : GroupSystem n, IsOrbit B y B.T P ∧ Passages.Graph.Past B.toVlasovBackground r u D Z Λ P

theorem deterministic (B : IntervalBackground) (r : Coordinates.Range)
    (u : Passages.Graph.Settings) (dp : 0 < D)
    (delta : r.δ' ≤ r.p.deltaStar) (hd : r.δ < ε) (hg : 4*r.γ < ε) (Z : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, Passages.Graph.Terminal r D Z n →
      ∀ {Λ : Finset ℝ} {y : State n}, complete B r u D Z Λ y → OriginalControl B C c ε y := by
  obtain ⟨C,Cp,q⟩ := rows r B u
  let l := TreeVolume.spanR B.toVlasovBackground r.β
  let c := TreeVolume.infR B.toVlasovBackground r.β
  refine ⟨max C l,c,Cp.trans_le (le_max_left ..),(TreeVolume.boundsR _ _).2,?_⟩
  filter_upwards [q,average (C:=C) r B u D Z dp hd hg] with n a₁ a₂ term Λ y data
  obtain ⟨start,P,o,p⟩ := data
  obtain ⟨hn,hc,x⟩ := p.graphs
  have g := Passages.Graph.at_first o delta term p.tests x
  have d := a₁ y P o start g.2.2
  have b := a₂ y P hn hc o p.tests g.1 d
  have ff : y ∈ safe 0 := o.input ▸ o.physical.initial
  refine ⟨⟨ff,?_,?_,d.sup,?_⟩,P,o,fun i => ⟨(d.full i).1,(d.full i).2.trans (le_max_left ..)⟩⟩
  · intro t ht i
    let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j,ne⟩ := exists_ne i
    rw [realized o ht]
    exact (d.ranges i j ne.symm t (by rwa [o.finish])).root.trans (le_max_right ..)
  · intro t ht i j ne
    rw [realized o ht,← o.physical.size]
    exact (d.ranges i j ne t (by rwa [o.finish])).phase.1
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_iff₀ np,← Real.rpow_add_one np.ne',show -1+ε+1=ε by ring]
  exact b

def Stopping (B : IntervalBackground) (ε : ℝ) :=
  ∃ (r : Coordinates.Range) (u : Passages.Graph.Settings) (D Z : ℝ) (Λ : Finset ℝ),
    0 < D ∧ r.δ' ≤ r.p.deltaStar ∧ r.δ < ε ∧ 4*r.γ < ε ∧
    (∀ᶠ n : ℕ in atTop, Passages.Graph.Terminal r D Z n) ∧
    High B (fun _ => complete B r u D Z Λ)

theorem proposition {a T : ℝ} (G : FlowData a T) (h : Stopping G.extended ε) :
    Rates.Proposition G ε := by
  obtain ⟨r,u,D,Z,Λ,dp,d,x,y,t,v⟩ := h
  obtain ⟨C,c,cp,kp,b⟩ := deterministic G.extended r u dp d x y Z
  refine ⟨C,c,cp,kp, v.mono ?_⟩
  filter_upwards [b,t] with n f g y z
  exact f g z

end
end CoulombR12.Strong
