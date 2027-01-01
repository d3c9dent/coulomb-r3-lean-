import CoulombR12.Returns.Selected
import CoulombR12.Exponents.Coarse

/-! The rate on a normalized physical interval with a short auxiliary extension. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Exponents
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat Passages Passages.Angles
open Returns (Weights Threshold Admissible returnCondition)
open Comparison (monitor)
open CoulombR12.Budget (launch)
open Monitor (Charge Observation)
open Reduction (lim)
open CoulombR12.Tree (μ₀ μ₁ d₀)
open Monitor (α₀)
open scoped CoulombR12.Volume
attribute [local instance high] Replay.liveEq
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  firstRank Sync.size Density.move
variable {n k b m r M₀ : ℕ} {a M d Z D v σ ε η χ β τ c d₁ D₁ θ e : ℝ}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {F : FlowData a σ} {cal : Calibration F.base}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {G₂ : ∀ n : ℕ, Set (State n)} {J₅ : ℕ → Set PhasePoint}
open Hierarchy (Coarse Fine mu)
open CoulombR3.Section4.Rates (below linear rank_cap rank_gaps coarseRank lastRank positive)
variable {ψ lam : ℝ} {K G : ℕ}

/-- After fixing the levels and the finite range of synchronisation tests,
choose all losses for the fine tests, the probe and the graph selection. -/
theorem rates (F : FlowData a σ) (hw : Admissible W F.toDensity)
    (short : a ≤ Local.localTime F.toDensity.M/4) (ep : 0 < e) :
    Rates.Proposition F e := by
  obtain ⟨M₀,uniform₀⟩ := Assembly.uniform F hw
  obtain ⟨r,w,ψ,ranked,p,slow,hd⟩ := coarse F M₀ ep
  obtain ⟨β,k,l⟩ := Pruning.tests w
  obtain ⟨τ,tp,level,row⟩ := (positive.and
    ((below (by positivity [Scales.pos w (w.g+1)] :
      0 < Scales.levels w (w.g+1)/10^8)).and (linear l.pos 100))).exists
  obtain ⟨ε,ti,slack⟩ := ((Scales.small w).and (below tp)).exists
  let D := selectionCut29 ε/2
  have dp : 0 < D := half_pos (selectionCut29_pos ti.1)
  have cut : D < selectionCut29 ε := half_lt_self (selectionCut29_pos ti.1)
  have du : D ≤ 1 := cut.le.trans (min_le_left ..)
  let C := 5+4/D^2
  have cp : 0 < C := by unfold C; positivity
  have maxp : 0 < Scales.maximum w :=
    (Scales.bounds w 0 0).1.trans (Scales.bounds w 0 0).2.1
  obtain ⟨γ,gp,gu,gm,gs,hg,gf⟩ := (positive.and
    ((below (by norm_num : (0:ℝ) < 1/20)).and ((below maxp).and
    ((below (half_pos tp)).and ((linear ep 4).and
    (below (by positivity [Fan.β₀_pos] : 0 < Fan.β₀/4000))))))).exists
  obtain ⟨c,hc,probe⟩ := Initial.probe_law F.extended (γ/2) gp gu
  let w' : Coordinates.Range := {w with
    β := γ/2, γ := γ, C := C, c := c, hβ := half_pos gp, hβγ := half_lt_self gp,
    hγ := gu, hC := cp, hc := hc}
  have coarse' : Coarse w' ψ r M₀ :=
    ⟨p.threshold,p.plain,p.opened,p.rank,p.delta,p.size,p.count,p.stars,p.zeta,
      p.lam,p.small,p.alpha,p.extra,p.fine,p.fineCount⟩
  have fine : Fine w' τ ε :=
    ⟨tp,level,fun i hi j hj => row.le.trans (l.floor i hi j hj).2,gs,slack⟩
  have tests : Pruning.Tests w' β (k+300) :=
    ⟨l.pos,l.floor,fun i hi j hj => (l.size i hi j hj).trans (Nat.le_add_right ..),l.upper⟩
  exact Hierarchy.solve uniform₀ hw short ranked coarse' fine slow (Nat.le_add_left ..) ti tests
    ((half_lt_self gp).trans gf).le gm dp du cut le_rfl probe hd hg

end
end CoulombR12.Exponents
