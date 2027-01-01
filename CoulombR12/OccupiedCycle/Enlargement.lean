import CoulombR12.OccupiedCycle.Parallel

/-! Application to the actual enlarged occupied sets, simultaneously at all three layers. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.OccupiedCycle
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}
open CycleIntegral (Plan orbits localFee)
open CycleRate (coin)
open CycleFunds (volumeCap volume_bound)
open Spread (atom)
open Returns.Chart (Dates Twin)
variable {N L κ ξ : ℝ} {z₁ z₂ : PhasePoint} {S : Threshold W ν}

omit [Fintype V] [DecidableEq V] in
/-- For a fixed positive gap it suffices to enlarge the common constant so
C D covers the entire signed time window. No upper cut on the actual span
or lower cut on the diameter at the deleted edge is used. -/
lemma global (F : FlowData a T) (dp : 0 < D) (dc : 2 ≤ C*D)
    (m : MeasurableSet G) (h : Lag.Scales C p q)
    (date : ∀ t ∈ G, ∀ i, t i ∈ Icc (-a) T)
    (low : ∀ i, (n:ℝ)^(-B) ≤ p i)
    (neg : ∀ t ∈ G, ∀ i, t i < 0 → |t i| * q i ≤ C*p i) :
    Tests a T C D B n p q G := by
  refine ⟨⟨h,dp,m,date,?_⟩,low,neg⟩
  intro t i j k
  obtain ⟨a₁,a₂⟩ := date t i j
  obtain ⟨b₁,b₂⟩ := date t i k
  rw [abs_le]
  constructor <;> linarith [F.haT,F.hT]

def valid (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) (κ : ℝ) :=
  ∀ n : ℕ, ∀ j : ℕ, j ≤ 2 → Buffered S κ n (Comparison.region F S κ n j)

lemma layers (F : FlowData a T) (S : Threshold W (Initial.law F.extended)) :
    ∃ κ, 0 < κ ∧ valid F S κ := by
  obtain ⟨κ,kp,h⟩ := layer_buffer S (Initial.initial_compact F) 3
  exact ⟨κ,kp,fun n j l => h n j (by omega)⟩

/-- A single enlargement and one threshold in n suffice simultaneously
for all permitted circuits, dates, spatial radii and speeds. -/
theorem prices (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : returnCondition W F.toDensity) (kp : 0 < κ) (safe : valid F S κ)
    (small : a ≤ Local.localTime F.toDensity.M/4) (dp : 0 < d) (sd : a ≤ d/4)
    (cp : 1 ≤ C) (bp : 0 < B) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2 →
      let K := Comparison.region F S κ n j
      Budget F C (Comparison.bound F κ) B η K n ∧
      ∀ p q r u : ℝ, 0 < p → p ≤ C^2 → 0 < q → 0 < r → (n:ℝ)^(-B) ≤ r → 0 < u →
        (∫⁻ t in separated a T d C p q r u, ∫⁻ z, both F.toDensity K C p q r u t z) ≤
          ENNReal.ofReal (C^12 * CycleBox.price^2 * (n:ℝ)^η/(q*u)) := by
  let R := Comparison.bound F κ
  filter_upwards [budgets F h S R small cp bp ep kp,parallel F h S R dp sd cp bp ep kp]
    with n bills pair j l
  let K := Comparison.region F S κ n j
  have ck : IsCompact K := S.compact_layer (Initial.initial_compact F) n κ j
  have bk : K ⊆ closedBall (0:PhasePoint) R := fun x h => mem_closedBall_zero_iff.mpr
    ((Comparison.range F S kp n j (by omega)).bound x h)
  exact ⟨bills K bk ck (safe n j l),pair K bk ck (safe n j l)⟩

end
end CoulombR12.OccupiedCycle
