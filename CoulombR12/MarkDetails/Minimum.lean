import CoulombR12.DominantDetails.External

/-! Lower bound on the physical distance at all times before the first marked test. Keep the full logarithmic loss. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.MarkDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit
open Passages Passages.Angles Passages.Individual
open CoreEstimate (Match)
open Returns (Threshold Weights)
variable {n : ℕ} {a T N Q D W M d β τ δ η c q h μ v b U X C t p L R : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {F : FlowData a T}
    {w : Coordinates.Range} {A : Graph.Settings} {Λ : Finset ℝ}
    {cal : Calibration F.base} {f : Profile P e.left e.right}

def logFee (cal : Calibration F.base) (A : Graph.Settings) (N : ℝ) :=
  A.A / cal.lower * Real.log N

theorem peak_cap (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e) :
    primary e ≤ logFee cal A P.N * P.N^(100*A.ψ) := by
  have u := Volume.lower_peak (z.cert _ (z.marks _ tag)) z.setup.n₃ A
  have l := (z.test.marked_bound tag).1
  have ln := Real.log_nonneg (by linarith [z.setup.n₃] : 1 ≤ P.N)
  apply le_of_mul_le_mul_left _ cal.lp
  refine u.trans ?_
  change A.A * Real.log P.N * Marks.weight e T A.Tbar A.A * e.initialScale ≤ _
  unfold logFee
  rw [←mul_assoc cal.lower,←mul_assoc cal.lower,mul_div_cancel₀ _ cal.lp.ne']
  exact (le_of_eq (by ring : A.A * Real.log P.N * Marks.weight e T A.Tbar A.A *
    e.initialScale = A.A * Real.log P.N * (e.initialScale * Marks.weight e T A.Tbar A.A))).trans
      (mul_le_mul_of_nonneg_left l (by positivity [A.ap]))

theorem below (np : 0 < N) (qp : 0 < Q) (hp : 0 < D) (hl : D ≤ X) :
    radius N Q / Real.sqrt X ≤ radius N Q / Real.sqrt D :=
  div_le_div_of_nonneg_left (Marks.radius_pos np qp).le
    (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hl)

theorem minimum (z : Dates.Ready cal A w.p Λ d M P) (tag : Marks.marked F.base A.ψ e)
    (ht : t ∈ Icc 0 P.t₁) :
    radius P.N e.initialScale / Real.sqrt (logFee cal A P.N * P.N^(100*A.ψ)) ≤
      P.r e.left e.right t := by
  obtain ⟨f,m⟩ := CoreEstimate.match_of (z.cert e (z.marks _ tag))
  have h := f.minimum _ ht
  rw [f.relations.1,m.speed,JumpTest.height m] at h
  have tr := Marks.trace z.setup.h0 e
  have dp : 0 < primary e := tr.hpos tr.first_mem
  exact (below P.hN (z.setup.pos e) dp (peak_cap z tag)).trans h

theorem slow (np : 0 < N) (qp : 0 < Q) (small : Q ≤ N^(-8*μ))
    (cap : X ≤ N^(2*μ)) (xp : 0 < X) :
    N^(-(1/2:ℝ)+3*μ) ≤ radius N Q / Real.sqrt X := by
  apply le_of_sq_le_sq _ (div_nonneg (Marks.radius_pos np qp).le (Real.sqrt_nonneg _))
  rw [div_pow,radius_sq np qp,Real.sq_sqrt xp.le,←Real.rpow_mul_natCast np.le,
    div_eq_mul_inv _ X,←mul_inv]
  have k := mul_le_mul (mul_le_mul_of_nonneg_left small np.le) cap xp.le (by positivity)
  refine le_trans (le_of_eq ?_) (inv_anti₀ (by positivity) k)
  rw [mul_comm N,←Real.rpow_add_one np.ne',←Real.rpow_add np,←Real.rpow_neg np.le]
  congr 1
  push_cast
  ring

end
end CoulombR12.MarkDetails
