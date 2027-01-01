import CoulombR12.DominantDetails.Bounds
import CoulombR12.LargeDeflection.Neighbors

/-! The true peak is attained. Both strict tests imply the four simultaneous asymptotic bounds along the physical pair. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DominantDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open LargeDeflection
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}

theorem attained (h0 : P.t₀ = 0) (e : LocalEdge P) :
    IsGreatest ((Passages.height P.N e.initialScale (P.r e.left e.right)) '' Icc 0 P.t₁)
      (primary e) := by
  have tr := Marks.trace h0 e
  refine ⟨⟨_,tr.first_mem,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact tr.maximum ht

theorem actual (S : Threshold W₀ (Initial.law F.extended)) (cal : Calibration F.base)
    (w : Coordinates.Range) (A : Graph.Settings) (Λ : Finset ℝ) (d M : ℝ)
    (cp : 0 < c) (ep : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} (e : LocalEdge P),
      Dates.Ready cal A w.p Λ d M P → Isolated F.base e A.ε →
      c*(S.s n)^2 < e.initialScale →
      c*(S.s n)^4*effective P.N e.initialScale < primary e →
      Tight P.N η e.initialScale (primary e) (Marks.weight e T A.Tbar A.A) := by
  let δ := η/6
  have dp : 0 < δ := by unfold δ;positivity
  filter_upwards [LargeDeflection.beat S cp dp,((tendsto_rpow_atTop dp).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (cal.theta^2),
    PairStage.logs cal A dp, tendsto_natCast_atTop_atTop.eventually
      (CrudeMark.major cal A dp)] with n floor max lg major P e reg iso fast high
  have dom : Dominant P.N δ e.initialScale (primary e) := by
    obtain ⟨f,m⟩ := CoreEstimate.match_of (reg.cert e iso)
    refine dominant P.hN cp (S.pos n) (S.bound n) (by rw [reg.size];exact floor)
      fast (m.speed ▸ f.hQ1) high ?_
    rw [←m.speed,←JumpTest.height m]
    have p : 0 < effective P.N f.Q := by unfold effective;positivity [P.hN,f.hQ]
    exact (f.deflection m.deflect).trans (mul_le_mul_of_nonneg_right
      (by rw [reg.size];exact max) p.le)
  exact ranges (by linarith [reg.setup.n₃]) dp (by unfold δ;linarith)
    dom measureReal_nonneg (PairStage.conversion reg lg iso)
    (CrudeMark.upper_mass reg major iso)

end
end CoulombR12.DominantDetails
