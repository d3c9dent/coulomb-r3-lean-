import CoulombR12.AdjacentChange.Change
import CoulombR12.AdjacentChange.Measured
import CoulombR12.AdjacentChange.Moment

/-! The measured weak deflection gives a signed force on the full interval. Its cost is small in the angular variable and controlled at the finer physical impulse scale. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.SpanDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Initial (ud ud_pos)
variable {N C Q M p q r h R K δ α ψ ε ι τ L : ℝ} {n : ℕ}

open Passages Passages.Angles Returns
open CoulombR3.Section2.Background
open ClampedField (Scale)
attribute [local irreducible] Force.go Density.move
variable {P : GroupSystem n} {e : LocalEdge P} {B : VlasovBackground} {cal : Calibration B}
    {f : Profile P e.left e.right} {T σ C₇ a D d β η u : ℝ} {U : Force T} {A : Graph.Settings}
    {Z : Set PhasePoint} {F : FlowData a T} {S : Scale}

/-- Both signs use the same pin. Its actual force cost is controlled even
when pin parameters are integrated outside the admitting set. -/
def field (S : Scale) (t : 0 ≤ T) (h : S.small ≤ 1/4) (σ : ℝ) (y v : R3) : Force T where
  g := fun s => S.B t y h σ s v
  int := by
    have eq : (fun s => S.B t y h σ s v) =
        (Ioi 0).indicator (fun s => S.aroundPin t y h σ s v) := by
      funext s
      by_cases b : 0 < s
      · simp only [Scale.B,ite_eq_left b,indicator_of_mem (mem_Ioi.mpr b)]
      rw [indicator_of_notMem (show s ∉ Ioi 0 from b),Scale.B,ite_eq_right b];rfl
    rw [eq]
    exact ((S.around_cont t y h σ v).continuousOn.integrableOn_compact
      isCompact_Icc).indicator measurableSet_Ioi

theorem oriented (S : Scale) (t : 0 ≤ T) (h : S.small ≤ 1/4)
    (hs : σ ∈ Icc 0 T) (y v : R3) (o : Bool) :
    (CoreForce.orient o (field S t h σ y v)).cost ≤ 2*S.impulse := by
  rw [CoreForce.orient_cost,Force.cost,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le t]
  exact (S.cycle_force t y h le_rfl hs v).1

def multiplier (cal : Calibration B) (A : Graph.Settings) (c N : ℝ) :=
  (32/c^2)*Real.sqrt (2*A.A*Real.log N/cal.lower)

lemma multiplier_nn (cal : Calibration B) (A : Graph.Settings) (c N : ℝ) :
    0 ≤ multiplier cal A c N := by unfold multiplier;positivity

theorem costs (m : CoreEstimate.Match cal f) (rn : S.n = P.N)
    (b : RetainedForce.Bin f C₇ S.c S.p S.q) (n₃ : 3 ≤ P.N)
    (bill : Dates.mass B A e ≤ 2*P.N^M) (ang : angle e ≤ P.N^(-2*ι₀))
    (fast : P.N^(-32*μ₁) ≤ 2*e.initialScale)
    (u : U.cost ≤ 2*S.impulse) :
    U.cost ≤ (64/S.c^2)*P.N^(-2*ι₀) ∧
    U.cost ≤ multiplier cal A S.c P.N*Marks.raw P.N (M/2) := by
  refine ⟨u.trans ?_,u.trans (AdjacentChange.impulse m A n₃ bill rn b)⟩
  obtain ⟨q,_,x⟩ := AdjacentChange.angle_for_bin m rn b ang fast
  rw [←rn] at x ⊢
  have a := AdjacentChange.angle_cost x
  have s := S.hc
  have r := S.hn
  calc
    _ ≤ 2*((32/S.c^2)*S.q*S.n^(-2*ι₀)) := by gcongr
    _ ≤ 2*((32/S.c^2)*1*S.n^(-2*ι₀)) := by gcongr
    _ = _ := by ring

theorem tiny (c : ℝ) :
    ∀ᶠ N : ℝ in atTop, (64/c^2)*N^(-2*ι₀) ≤ 1 := by
  have p := CyclePowers.angles
  have t : Tendsto (fun N : ℝ => (64/c^2)*N^(-2*ι₀)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 2*ι₀ by positivity)).const_mul (64/c^2)
  exact t.eventually (ge_mem_nhds zero_lt_one)

end
end CoulombR12.SpanDetails
