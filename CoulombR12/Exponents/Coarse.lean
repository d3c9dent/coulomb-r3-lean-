import CoulombR12.Exponents.Ranks

/-! Choose the coarse range, including the rank gaps and cumulative costs. -/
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
open Returns (Weights Threshold Hypotheses returnCondition)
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

lemma coarse (F : FlowData a σ) (M₀ : ℕ) (ep : 0 < e) :
    ∃ r w ψ, Ranks.Enough r ∧ Coarse w ψ r M₀ ∧
      Graph.inflation F.base ψ ≤ Initial.ud/4 ∧ w.δ < e := by
  obtain ⟨r,K,ranked,hk,threshold,plain,opened⟩ := ranks M₀
  let G := coarseRank hk (1/20)
  obtain ⟨lam,lp,ll,ls,lm,lg⟩ := weights G
  obtain ⟨ψ,pp,pl,slow⟩ := inflation F lp
  have cube : 0 < lam/1000000/100 := by positivity
  obtain ⟨δ',dp,du,ds,dt⟩ := (positive.and
    ((below (by norm_num : (0:ℝ) < 1/10)).and ((below cube).and (below ep)))).exists
  let δ := δ'/2
  have pd : 0 < δ := half_pos dp
  have lt : δ < δ' := half_lt_self dp
  let g := coarseRank hk δ
  let R := lastRank hk δ
  have bound : 0 < 1/10^7*((g:ℝ)+1)^(-4:ℤ) := by positivity
  obtain ⟨α,ap,gaps,ar,size,small,extra,al⟩ := (positive.and
    ((rank_gaps hk pd (lt.trans du)).and ((linear (zero_lt_one' ℝ) R).and
    ((below bound).and ((linear pp (10^4)).and
    ((linear pp (400*((g:ℝ)+1)^3)).and (below lp))))))).exists
  obtain ⟨ν,vp,vs,va,fine,fineCount⟩ := (positive.and ((below cube).and
    ((below (show 0 < α/100 by positivity)).and
    ((below (show 0 < ψ/10^9 by positivity)).and
      (linear (by positivity : 0 < ψ/100) g))))).exists
  let p : LocalTestParams := ⟨lam,100*lam,δ',ν,lp,ll,le_rfl,ls,dp,ds,vp,vs⟩
  have z : 10*lam < 1/100 := by norm_num at ll; linarith only [ll]
  let w : Coordinates.Range := {
    K := K, δ := δ, δ' := δ', α := α, ζ := 10*lam
    β := 1/80, γ := 1/40, C := 1, c := 1, p := p
    hk := hk, hd := pd, hd' := lt, hu := du, ha := ap, hz := le_rfl, hu' := z
    hβ := by norm_num, hβγ := by norm_num, hγ := by norm_num
    hC := zero_lt_one, hc := zero_lt_one, hα := va
    ar := by change α*(R:ℝ) < 1; rwa [mul_comm] }
  refine ⟨r,w,ψ,ranked,⟨threshold,plain,opened,gaps,le_rfl,size,?_,rfl,rfl,lm,?_,
    small.le,extra.le,fine,?_⟩,slow,lt.trans dt⟩
  · change (g:ℝ)*(10*lam+24*lam+α) < d₀/100
    calc
      _ ≤ (G:ℝ)*(35*lam) := mul_le_mul (Nat.cast_le.mpr (rank_cap hk δ))
        (by linarith only [al]) (by positivity) (by positivity)
      _ = ((G:ℝ)*35)*lam := (mul_assoc ..).symm
      _ < _ := lg
  · rw [w.p.a_eq]
    exact pl
  change ν*(g:ℝ) ≤ ψ/100
  rw [mul_comm]
  exact fineCount.le

end
end CoulombR12.Exponents
