import CoulombR12.CommonStop.Study

/-! Only after the finite graph and terminal cutoffs have been fixed do we choose the coefficient of the graph weights. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.CommonStop
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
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
set_option maxRecDepth 4096
open Assembly (Terms)
open CoulombR3.Section3.Stop (Decay)
open CoulombR3.Section4.Marginal (Free)

theorem select
    (uniform₀ : ∀ (w : Coordinates.Range) (A : Graph.Settings), Initial.fineMark A.ψ →
      ∃ (S : Threshold W (Initial.law F.extended)) (c d D : ℝ) (m : ℕ)
        (G : ∀ n, Set (State n)), Integrals.Parameters F S w A c d D m M₀ G)
    (hw : Admissible W F.toDensity) (short : a ≤ Local.localTime F.toDensity.M/4)
    (ranked : Ranks.Enough r) (p₀ : Coarse w ψ r M₀)
    (early : Budget.Early F w cal Λ d ε β k)
    (ep : 0 < η) (eu : η ≤ w.p.nu)
    (small : w.α < 1/10^7*((w.g:ℝ)+1)^(-4:ℤ))
    (dp : 0 < D) (du : D ≤ 1) (cut : D < selectionCut29 ε) (cc : 5+4/D^2 ≤ w.C)
    (q : High F.extended (fun _ => Initial.tested F.extended w.β w.γ w.c))
    (hd : w.δ < e) (hg : 4*w.γ < e)
    (choose : ∀ x : ℝ, 0 < x → ∃ A : Graph.Settings, A.A ≤ x ∧ Budget.Late F w cal A v ∧
      Seeds.Room w A ∧ Terms w A Λ θ v η τ d ε k r M₀ ∧ Initial.limits F w A) :
    Nonempty (Study F W e) := by
  let b := lim w.g k η
  obtain ⟨Z,z,h⟩ := ((Seeds.early early ep eu early.tests.pos small).and
    (Pruning.small_trees w b)).exists
  obtain ⟨x,p,s⟩ := z D dp du cut cc (b+1)
  obtain ⟨A,u,l,r₁,t,i⟩ := choose x p
  obtain ⟨S,c,d₁,D₁,m,G,par⟩ := uniform₀ w A l.mark
  obtain ⟨J,safe,all⟩ := Measured.iid F hw
  have good := safe.mono fun n z => z.1
  have inp := s A v l u r₁
  have cost := Assembly.costs par inp hw short ranked dp (h D dp) t (Nat.succ_pos _) (Nat.le_succ _) good
  refine ⟨w,A,cal,Λ,S,c,d₁,D₁,m,M₀,G,J,Z,D,d,ε,θ,β,v,η,τ,k,b+1,r,
    dp,hd,hg,par,inp,t,ranked,good,Monitor.entries F w A hw i inp.std.tests.pos q,
    Budget.high_launch par all,cost,limits p₀,?_⟩
  intro d' lo hi
  obtain ⟨lt,afford⟩ := varying p₀ l lo hi
  exact ⟨s A d' lt u r₁,afford⟩

end
end CoulombR12.CommonStop
