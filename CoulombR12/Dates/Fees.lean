import CoulombR12.Dates.Point
import CoulombR12.Extraction.Separate

/-! Divide the secondary-peak error by the physical mass using the lower bound from the central passage. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dates
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
variable {n g k i j m : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M : ℝ}
    {P : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {I H : Full n}
    {X : Pins.Graphs n} {a₀ s₀ : ℕ → ℝ}
    {E : Sym2 (Fin n) → Set ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size

open Angles Individual Extraction
variable {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {Tbar A₀ C ℓ R Q v w θ γ η c₁ c₂ : ℝ}
    {i j : Fin n} {F : Profile P i j}
    {m₀ : ℕ} {μ : Measure ℝ} {U : Set ℝ}
variable (h : Graph.Setup P)

def band (e : LocalEdge P) (M : ℝ) := {t | |t-centre e| ≤ M*duration e}

def tailCost (cal : Calibration B) :=
  (cal.Cq / cal.c) ^ 2 * (1 + cal.C * cal.Cq) ^ 2 / cal.lower +
    cal.qf * (cal.c ^ 3)⁻¹ * ((8 * cal.C ^ 3) * cal.qf)
def averageCost (cal : Calibration B) := (2 / B.T) * cal.K2 / cal.lower
def errorCost (cal : Calibration B) :=
  (cal.Cq^2 + cal.qf * (2+Real.log cal.Cq)^2 * cal.K3) / cal.lower

theorem costs (cal : Calibration B) :
    0 ≤ tailCost cal ∧ 0 ≤ averageCost cal ∧ 0 ≤ errorCost cal := by
  have hq : 0 < cal.qf := by
    unfold Calibration.qf
    positivity [zero_lt_one.trans_le cal.cq,Real.log_nonneg cal.cq]
  unfold tailCost averageCost errorCost
  exact ⟨by positivity [cal.cp,cal.Cp,cal.lp],by positivity [B.hT,cal.pos2,cal.lp],
    by positivity [cal.pos3,cal.lp]⟩

lemma transfer_error {w Q D U K L A C m : ℝ} (q : 0 < Q) (l : 0 < L)
    (a : 0 < A) (k : 0 < K) (mn : 0 ≤ m)
    (base : (A*L)⁻¹ * K * (D/Q) ≤ w)
    (pay : C/K * L^2 * U ≤ m*D) :
    C/A * L * U/Q ≤ m*w := by
  apply le_trans _ (mul_le_mul_of_nonneg_left base mn)
  calc
    _ = (C/K * L^2 * U) * (K / (A*L*Q)) := by field_simp
    _ ≤ (m*D) * (K / (A*L*Q)) :=
      mul_le_mul_of_nonneg_right pay (by positivity)
    _ = _ := by field_simp

theorem relative_error (u : Settings) (n₃ : 3 ≤ P.N) (mn : 0 ≤ θ)
    (ap : cal.Applies e)
    (small : errorCost cal * Real.log P.N^2 * secondary e (cell B.T B.L0) ≤ θ*primary e)
    (F : Profile P e.left e.right)
    (hf : F.Q = e.initialScale) (hq : F.Cq = cal.Cq)
    (hl : F.lag = cell B.T B.L0) (hc : F.K₃ = cal.K3) :
    excess F u.A ≤ θ * mass B u e := by
  have p := cal.lower_bound u.ap u.tp n₃ e ap
  rw [from_weight F hf] at p
  have hqf : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [hq]
  have x : secondary e (cell B.T B.L0) = F.ss := by unfold Profile.ss; rw [hf,hl]; rfl
  have z : primary e = F.Dscale := by rw [F.peak_eq,hf]; rfl
  rw [x,z] at small
  have v := excess_bound (F:=F) n₃ u.ap
  rw [hqf,hq,hc] at v
  refine v.trans (transfer_error F.hQ (log_pos_of_three_le n₃) u.ap cal.lp mn ?_ small)
  rw [F.Dscale_eq,mul_div_cancel_left₀ _ F.hQ.ne']
  exact p

end
end CoulombR12.Dates
