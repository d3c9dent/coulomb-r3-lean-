import CoulombR12.RankStart.Before

/-! An upper integral over all realizations, and the event that some physical realization hits any rank threshold. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.RankStart
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section2.Particles
open CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section2.Background
open Passages Returns Exceptional Initial
variable {n k : ℕ} {a T b s D Z σ : ℝ} {F : FlowData a T} {W : Weights}
  {y : State n} {P : GroupSystem n} {u : Graph.Settings} {r : Coordinates.Range}
  {J : Set PhasePoint} {E : Set (State n)} {hn : 3 ≤ n}
set_option synthInstance.maxSize 8192

def peak (F : FlowData a T) (u : Graph.Settings) (D Z : ℝ)
    (hn : 3 ≤ n) (k : ℕ) (y : State n) : ℝ≥0∞ :=
  ⨆ (P : GroupSystem n) (_ : ∃ s, Strong.IsOrbit F.extended y s P)
    (c : P.cls = fun _ => 0), ENNReal.ofReal (StartSeries.total n k (entry F u D Z hn c))

def hit (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings) (D Z : ℝ)
    (hn : 3 ≤ n) :=
  {y : State n | ∃ (P : GroupSystem n) (s : ℝ), Strong.IsOrbit F.extended y s P ∧
    ∃ (c : P.cls = fun _ => 0) (g : ℕ), g ≤ r.R ∧
      (n:ℝ)^(rankThreshold r.K r.δ g) ≤ entry F u D Z hn c g}

lemma actual (o : Strong.IsOrbit F.extended y s P) (u : Graph.Settings)
    (D Z : ℝ) (hn : 3 ≤ n) (k : ℕ) (c : P.cls = fun _ => 0) :
    ENNReal.ofReal (∑ g ∈ Finset.range (k+1), (n:ℝ)^(Opening.rate*g)*
      Graph.rank (background F) u D Z hn (Sync.labels hn c) g 0) ≤ peak F u D Z hn k y :=
  le_iSup_of_le P (le_iSup_of_le ⟨s,o⟩ (le_iSup_of_le c le_rfl))

theorem dominated (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (hz : u.ζ ≤ Opening.rate)
    (e : Before F r u b J y) (D Z : ℝ) (hn : 3 ≤ n) :
    peak F u D Z hn r.R y ≤ ENNReal.ofReal ((r.R:ℝ)+1) *
      Leaves.cover (bothKernel m p u.ap nl l) (Fin n) r.R y := by
  refine iSup_le fun P => iSup_le fun h => iSup_le fun c => ?_
  obtain ⟨s,o⟩ := h
  exact StartSeries.total_le (billed m p nl l hz e o D Z hn c)

theorem threshold (m : MeasurableSet J) (p : paid F n u.ψ J)
    (nl : 1 < (n:ℝ)) (l : 1 ≤ Real.log n) (hz : u.ζ ≤ Opening.rate)
    (hk : 2 ≤ Opening.rate*r.K) (e : Before F r u b J y)
    (t : y ∈ hit F r u D Z hn) :
    ENNReal.ofReal ((n:ℝ)^(1+r.δ)) ≤ Leaves.cover (bothKernel m p u.ap nl l) (Fin n) r.R y := by
  obtain ⟨P,s,o,c,g,hg,h⟩ := t
  refine le_trans ?_ (billed m p nl l hz e o D Z hn c g hg)
  apply ENNReal.ofReal_le_ofReal
  refine (Real.rpow_le_rpow_of_exponent_le nl.le (Opening.lower hk (r.hd'.trans r.hu).le g)).trans ?_
  rw [Real.rpow_add (zero_lt_one.trans nl),mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end CoulombR12.RankStart
