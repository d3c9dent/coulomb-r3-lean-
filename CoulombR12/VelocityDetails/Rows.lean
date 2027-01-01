import CoulombR12.Binned.Alarm
import CoulombR3.Section3.SpeedRadius

/-! All three velocity rows in manuscript order. The W row keeps lambda, before any weakening to sigma/2. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.VelocityDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open VelocityTest (logOK Row radExp)
open Binned (Bound Near Pair near wt_le)
variable {N γ ν : ℝ}

theorem weight_row (p : LocalTestParams) : Row p p.rho p.lam := by
  have a := VelocityTest.dyadic p
  have u := p.hlam_lt
  norm_num at u
  exact ⟨a.floor,a.low.trans (by unfold LocalTestParams.sigma;linarith [p.hlam_pos]),
    a.high,by linarith⟩

include tr in
theorem weight (bd : Bound F w A B) (l : ℕ)
    (u : B.N^w.p.lam ≤ Wt e T A.Tbar A.A (e.scaleWindow l) B.t₁)
    (v : B.N^(1-w.p.rho) * LocalEdge.dyadicScale l^2 ≤ Wt f T A.Tbar A.A univ B.t₁) :
    Near w F e (LocalEdge.dyadicScale l) ∧
      B.N^w.p.lam ≤ Marks.weight e T A.Tbar A.A ∧
      B.N^(1-w.p.rho) * LocalEdge.dyadicScale l^2 ≤ Marks.weight f T A.Tbar A.A := by
  have a : (e.scaleWindow l).Nonempty := by
    by_contra! h
    rw [Wend _ _ _ _ tr.pos.le,h,measureReal_empty] at u
    exact (Real.rpow_pos_of_pos B.hN _).not_ge u
  obtain ⟨t,m⟩ := a
  exact ⟨near bd ⟨le_min tr.pos.le (le_max_right ..),min_le_left ..⟩ m.2,
    u.trans (wt_le tr _ _), v.trans (wt_le tr _ _)⟩

include tr in
theorem rows (bd : Bound F w A B) (lg : logOK w.p A.A n) (adj : e.Adj f)
    (test : Binned.shell F A w.p e f ∨ Binned.pointTest F A w.p e f) :
    Pair F w A e f w.p.rho w.p.lam ∨ Pair F w A e f w.p.rho (w.p.sigma/2) ∨
    Pair F w A e f w.p.rhoStar w.p.lamStar := by
  rcases test with ⟨j,win,u|u,v⟩|p
  · obtain ⟨a,b,c⟩ := weight tr bd j u v
    exact .inl ⟨adj,_,a,.inl ⟨b,c⟩⟩
  · right;left
    have a : (e.scaleWindow j).Nonempty := by
      by_contra! h
      have q := u.2
      rw [Dend _ _ tr.pos.le,h,measureReal_empty] at q
      exact (Real.rpow_pos_of_pos B.hN _).not_ge q
    obtain ⟨t,m⟩ := a
    exact ⟨adj,LocalEdge.dyadicScale j,
      near bd ⟨le_min tr.pos.le (le_max_right ..),min_le_left ..⟩ m.2,
      .inl ⟨Binned.d_bin tr (p:=w.p) (by rw [tr.setup.size];exact lg) u.1 u.2,v.trans (wt_le tr _ _)⟩⟩
  exact .inr (.inr ⟨adj,e.initialScale,near bd ⟨le_rfl,tr.pos.le⟩ le_rfl,
    .inr ⟨p.1.trans (wt_le tr _ _),p.2.trans (wt_le tr _ _)⟩⟩)

end
end CoulombR12.VelocityDetails
