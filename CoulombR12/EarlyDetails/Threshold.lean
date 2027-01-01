import CoulombR12.MarkDetails.Minimum

/-! At the first self test the product is exactly the threshold. Logarithmic losses on both sides are explicit for the height and the physical pin radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.EarlyDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Scattering (halfCore)
open MarkDetails (logFee)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R J ψ Ω ν : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

def upperFee (cal : Calibration F.base) (A : Graph.Settings) (N : ℝ) :=
  Dates.cost cal A * Real.log N

theorem self (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e)
    (hit : P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A) :
    e.initialScale * Marks.weight e T A.Tbar A.A = P.N^(100*A.ψ) ∧
    primary e ≤ logFee cal A P.N * P.N^(100*A.ψ) ∧
    P.N^(100*A.ψ) ≤ upperFee cal A P.N * primary e := by
  refine ⟨le_antisymm (z.test.marked_bound tag).1 hit,MarkDetails.peak_cap z tag,hit.trans ?_⟩
  have iso := z.marks _ tag
  obtain ⟨G,x,_⟩ := z.cert e iso
  have eq : G.Dscale = primary e := by rw [G.peak_eq,x];rfl
  have u := Dates.mass_upper A z.setup.n₃ (z.cert _ iso)
  change _ * Dates.mass F.base A e ≤ _
  rw [←x] at u ⊢
  rw [←eq,G.Dscale_eq,mul_left_comm (upperFee cal A P.N)]
  exact mul_le_mul_of_nonneg_left u G.hQ.le

theorem profile (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e)
    (hit : P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A)
    (m : Match cal f) :
    let level := P.N^(100*A.ψ)
    let R := radius P.N e.initialScale
    R / Real.sqrt (logFee cal A P.N * level) ≤ f.p ∧
    f.p ≤ R / Real.sqrt (level / upperFee cal A P.N) ∧
    level ≤ upperFee cal A P.N * (cal.theta^2*effective P.N e.initialScale) := by
  obtain ⟨_,hi,lo⟩ := self z tag hit
  rw [←JumpTest.height m] at hi lo
  have pos : 0 < upperFee cal A P.N :=
    pos_of_mul_pos_left ((Real.rpow_pos_of_pos P.hN _).trans_le lo) f.Dscale_pos.le
  dsimp only
  rw [f.relations.1,m.speed]
  refine ⟨MarkDetails.below P.hN (z.setup.pos e) f.Dscale_pos hi,
    MarkDetails.below P.hN (z.setup.pos e) (by positivity [P.hN])
      ((div_le_iff₀' pos).mpr lo),?_⟩
  rw [←m.speed]
  exact lo.trans (mul_le_mul_of_nonneg_left (f.deflection m.deflect) pos.le)

end
end CoulombR12.EarlyDetails
