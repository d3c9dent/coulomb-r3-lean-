import CoulombR12.Dates.Fees

/-! Relative tail at any measured width when the primary peak is high and the secondary peak is smaller by a power. -/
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

structure Peak (cal : Calibration B) (d : ℝ) (e : LocalEdge P) : Prop where
  profile : cal.Applies e
  height : P.N ^ (-(1/10:ℝ)) ≤ primary e
  second : secondary e (cell B.T B.L0) ≤ P.N^(-2*d)*primary e

lemma width_product (F : Profile P i j) (hn : 1 ≤ P.N)
    (h : P.N^(-(1/10:ℝ)) ≤ F.Dscale) :
    F.p * F.Q ≤ P.N^(-(1/3:ℝ)) := by
  have np := P.hN
  have pp := F.p_pos
  have qp := F.hQ
  have w : F.p^2 * F.Q ≤ P.N^(1/10:ℝ)/P.N := by
    rw [le_div_iff₀ np,mul_comm,←mul_assoc]
    rw [Real.rpow_neg np.le] at h
    exact (inv_le_inv₀ (by positivity) (by positivity : 0 < P.N * F.p ^ 2 * F.Q)).mp h
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_of_le_one qp.le F.hQ1 (by decide : 2 ≠ 0))
    (sq_nonneg F.p)).trans
  apply w.trans
  rw [←Real.rpow_mul_natCast np.le]
  conv_lhs => rhs; rw [←Real.rpow_one P.N]
  rw [←Real.rpow_sub np]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

lemma width_edge (a : Peak cal d e) (hn : 1 ≤ P.N) :
    impact e * e.initialScale ≤ P.N^(-(1/3:ℝ)) := by
  obtain ⟨F,q,_⟩ := a.profile
  have z : F.Dscale = primary e := by rw [F.peak_eq,q]; rfl
  rw [←q]
  exact width_product F hn (a.height.trans_eq z.symm)

theorem relative (u : Settings) (a : Peak cal d e) (hn : 3 ≤ P.N)
    (mp : 1 ≤ M) (tp : 0 ≤ θ)
    (s : errorCost cal * Real.log P.N^2 * P.N^(-2*d) ≤ θ)
    (l : averageCost cal * Real.log P.N * P.N^(-(1/3:ℝ)) ≤ θ) :
    (physical B u e).real (band e M)ᶜ ≤
      (tailCost cal * (M^2)⁻¹ + θ + θ) * mass B u e := by
  obtain ⟨F,q,f,c,w,t,g,_,_⟩ := a.profile
  obtain ⟨i,j⟩ := constants F t g f
  have nn := log_pos_of_three_le hn
  have x := mul_le_mul_of_nonneg_left a.second
    (mul_nonneg (costs cal).2.2 (sq_nonneg (Real.log P.N)))
  rw [←mul_assoc] at x
  have v := relative_error u hn tp a.profile
    (x.trans (mul_le_mul_of_nonneg_right s
      ((Real.rpow_nonneg P.hN.le _).trans a.height))) F q w g j
  have z := F.weightMeasure_tail B.hT u.tp u.ap hn (F.law.st.trans_eq t) mp
  have zeq : (band e M)ᶜ = {x | M * F.h < |x-F.tau|} := by
    ext x
    simp only [band,mem_compl_iff,mem_ofPred_eq,width_eq F q,not_le]
    rfl
  have full : mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap hn (F.law.st.trans_eq t)
  have eq : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [w]
  dsimp only at z
  rw [zeq,add_mul]
  apply z.trans
  rw [w,f,c,eq,i,←full,q]
  apply add_le_add _ v
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (width_edge a (by linarith)) (mul_nonneg (costs cal).2.1 nn.le)).trans l)

end
end CoulombR12.Dates
