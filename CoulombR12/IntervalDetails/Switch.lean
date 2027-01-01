import CoulombR12.IntervalDetails.Move

/-! Cancel the original graph inverse on each old section before reassigning the time. The new integrand retains the positive-section event. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

lemma cancel {μ : Measure ℝ} {B₀ H₀ V : ℝ≥0∞} {J₁ : Set ℝ}
    (total : μ univ = V) (v : V ≠ 0) (f : V ≠ ⊤) (est : B₀ ≤ μ J₁ * H₀)
    (S : Set ℝ) (C₀ : ℝ≥0∞) :
    V⁻¹ * B₀ * (∫⁻ _ in S, C₀ ∂μ) ≤
      ∫⁻ _ in J₁, (if μ S ≠ 0 then C₀ * H₀ else 0) ∂μ := by
  rw [setLIntegral_const,setLIntegral_const]
  by_cases a : μ S = 0
  · simp [a]
  rw [ite_eq_left a]
  calc
    _ ≤ V⁻¹ * B₀ * (C₀ * V) :=
      mul_le_mul_right (mul_le_mul_right ((measure_mono (subset_univ S)).trans_eq total) _) _
    _ = (V⁻¹ * V) * B₀ * C₀ := by ac_rfl
    _ = B₀ * C₀ := by rw [ENNReal.inv_mul_cancel v f,one_mul]
    _ ≤ μ J₁ * H₀ * C₀ := mul_le_mul_left est _
    _ = _ := by ac_rfl

include reg off in
theorem switch (e : LocalEdge B) (p : LocalTestParams) (i : ℕ)
    (S : Set ℝ) (C₀ : ℝ≥0∞) :
    (ENNReal.ofReal (Graph.total F.base A f B.t₁))⁻¹ *
      ENNReal.ofReal (B.N^(10*p.chi)*charge e f p) *
        (∫⁻ _ in S, C₀ ∂Dates.fresh F.base A w i M f) ≤
      ∫⁻ _ in freshWindow A p e f,
        (if Dates.fresh F.base A w i M f S ≠ 0 then
          C₀ * ENNReal.ofReal (newRate F.base A p f) else 0) ∂Dates.fresh F.base A w i M f := by
  obtain ⟨u,v⟩ := original reg (f:=f) i
  exact cancel u (ENNReal.ofReal_pos.mpr v).ne' ENNReal.ofReal_ne_top
    (into reg off e p i) S C₀

include reg in
theorem new_bound (p : LocalTestParams) (f : LocalEdge B) :
    newRate F.base A p f ≤ B.N^(10*p.chi)*(A.A*Real.log B.N) := by
  exact div_le_self (mul_nonneg (Real.rpow_nonneg B.hN.le _)
    (mul_nonneg A.ap.le (Real.log_nonneg reg.jump.one)))
    (reg.setup.ratio_lb F.base A f ⟨reg.date.le,le_rfl⟩)

end
end CoulombR12.IntervalDetails
