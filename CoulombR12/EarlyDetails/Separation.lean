import CoulombR12.EarlyDetails.Threshold

/-! The self threshold lies above the slow scale and forces separation simultaneously for every eligible ladder index. -/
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

theorem separate (cal : Calibration F.base) (w : Coordinates.Range) (A : Graph.Settings)
    (Λ : Finset ℝ) (d M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n} {e : LocalEdge P},
    Dates.Ready cal A w.p Λ d M P → Marks.marked F.base A.ψ e →
    P.N^(100*A.ψ) ≤ e.initialScale * Marks.weight e T A.Tbar A.A →
    P.N^(99*A.ψ) ≤ primary e ∧ Marks.cutoff P.N A.ψ < e.initialScale ∧
    P.N^(3*(10*A.ψ)) < effective P.N e.initialScale ∧
    ∀ ν ∈ Λ, 0 < ν → 4*ν < 99*A.ψ → Extraction.Separate F.base A ν e := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (CrudeMark.major cal A A.pp),
    ((tendsto_rpow_atTop A.pp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      (cal.theta^2)] with n lg top P e z tag hit
  have a := z.cert _ (z.marks _ tag)
  have b := hit.trans (CrudeMark.upper_mass z lg (z.marks _ tag))
  have hi : P.N^(99*A.ψ) ≤ primary e := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos P.hN A.ψ)
    rw [←Real.rpow_add P.hN,show A.ψ+99*A.ψ=100*A.ψ by ring]
    exact b
  have nn : 1 < P.N := by linarith [z.setup.n₃]
  have k (ν : ℝ) (u : 4*ν < 99*A.ψ) : P.N^(4*ν) < primary e :=
    (Real.rpow_lt_rpow_of_exponent_lt nn u).trans_le hi
  have p : cal.theta^2 ≤ P.N^(10*A.ψ) :=
    le_trans (by rw [z.size];exact top : cal.theta^2 ≤ P.N^A.ψ)
      (Real.rpow_le_rpow_of_exponent_le nn.le (by linarith [A.pp]))
  have s : Marks.cutoff P.N A.ψ < e.initialScale :=
    lt_of_not_ge (fun l => (k _ (by linarith [A.pp] : 4*(10*A.ψ) < 99*A.ψ)).not_ge
      (Extraction.slow_height a P.hN p l))
  refine ⟨hi,s,?_,?_⟩
  · unfold effective
    refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ s
      (Real.rpow_nonneg P.hN.le _) (by decide : (3:ℕ) ≠ 0)) P.hN)
    unfold Marks.cutoff
    rw [←Real.rpow_mul_natCast P.hN.le,mul_comm P.N,←Real.rpow_add_one P.hN.ne']
    congr 1;push_cast;ring
  intro ν hv pos b
  exact ⟨tag,k ν b,lt_of_not_ge (fun l => (k ν b).not_ge
    (Extraction.slow_height a P.hN (z.scale _ hv) l)),z.test.marked_cap tag a z.jump hv
      ((Real.rpow_le_rpow_of_exponent_le nn.le (by linarith : 2*ν ≤ 4*ν)).trans_lt (k ν b))⟩

end
end CoulombR12.EarlyDetails
