import CoulombR12.RankStart.Average
import CoulombR12.RankStart.Probability

/-! One measurable event of polynomially high probability, chosen before any graph sum or rank is tested. -/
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

theorem joint (F : FlowData a T) (r : Coordinates.Range) (u : Graph.Settings)
    (hw : Admissible W F.toDensity) (p : limits F r u) (bp : 0 < b) :
    ∃ (E : ∀ n, Set (State n)) (U : ℕ → Set PhasePoint),
      (∀ n, MeasurableSet (E n)) ∧ High F.extended (fun n y => y ∈ E n) ∧
      (∀ n y, y ∈ E n → Before F r u b (U n) y) ∧
      ∀ᶠ n : ℕ in atTop, ∀ (hn : 3 ≤ n) (D Z : ℝ),
        (upper F u D Z hn r.R (E n) ≤ ENNReal.ofReal (series F u n r.R) ∧
          series F u n r.R ≤ 2*StartSeries.charge r.R*n) ∧
        (samples F.extended (Fin n) (E n ∩ hit F r u D Z hn) ≤
          ENNReal.ofReal (Start.graphFee r.R*n/(n:ℝ)^(1+r.δ)) ∧
          Start.graphFee r.R*n/(n:ℝ)^(1+r.δ) = Start.graphFee r.R*(n:ℝ)^(-r.δ)) := by
  obtain ⟨U,w,h⟩ := before F r u hw p bp
  let E := High.domain F.extended (fun n => Before F r u b (U n))
  have e (n) (y) (a : y ∈ E n) : Before F r u b (U n) y := High.valid a
  refine ⟨E,U,fun _ => High.dom_meas,w.full,e,?_⟩
  filter_upwards [h,enough_log,log_room p.2.1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*Start.labelRate r.R*Initial.constant F.extended u.A))]
    with n v l g fit hn D Z
  have nl : 1 < (n:ℝ) := lt_of_lt_of_le (by norm_num : (1:ℝ) < 3) (by exact_mod_cast hn)
  exact ⟨estimate v.1 v.2 nl l p.2.2.2 (e n) D Z hn fit g,
    probability v.1 v.2 nl l p.2.2.2 p.2.2.1 (e n) D Z hn fit g⟩

end
end CoulombR12.RankStart
