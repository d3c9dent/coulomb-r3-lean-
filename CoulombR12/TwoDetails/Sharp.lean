import CoulombR12.PairKernel.Alignment

/-! Sharp initial and isolated products with the log to the power −1/2. Apply the same calibrated bin witness before weakening to the base radius. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TwoDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles TwoChords Lag
open TwoChords.Residence (base thin thick reserve equivalent)
open Asymptotics
open CoulombR12.Tree (μ₀ μ₁)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n : ℕ} {N a b ℓ x y u v τ ξ δ q r R L K C D E β ψ T p Q G M ε μ σ t s : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range} {J : Set ℝ}
    {X Y Z : ℝ → PhasePoint}

open PairKernel
variable {B : VlasovBackground} {A : Graph.Settings} {U : Calibration B}

/-- Keep the logarithmic factor of the witness until the final comparison with b₀. -/
def floor (N μ C : ℝ) := Marks.raw N (-μ/2) / Real.sqrt (C*Real.log N)

lemma inverse (np : 0 < N) (pp : 0 < p) (qp : 0 < q) (lg : 0 < C*Real.log N)
    (h : (N*p^2*q^2)⁻¹ ≤ C*Real.log N*N^μ) :
    floor N μ C ≤ p*q := by
  have g := one_div_le_one_div_of_le (by positivity) h
  rw [one_div,one_div,inv_inv,mul_assoc N,←mul_pow] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [floor,div_pow,Real.sq_sqrt lg.le,Marks.raw,←Real.rpow_mul_natCast np.le]
  push_cast
  rw [show (-(1/2:ℝ)+ -μ/2)*2 = -1-μ by ring,Real.rpow_sub np,Real.rpow_neg np.le,
    Real.rpow_one]
  apply le_of_mul_le_mul_left _ np
  refine le_trans ?_ g
  exact le_of_eq (by field_simp)

theorem initial (h : Facts B w A U P) (he : Light B A μ e) :
    floor P.N μ A.A ≤ P.r e.left e.right 0 * e.initialScale ∧
    P.r e.left e.right 0 * e.initialScale ≤ PairKernel.raw B w * e.initialScale ^ 2 := by
  have lg := mul_pos A.ap (log_pos_of_three_le h.setup.n₃)
  have u : P.r e.left e.right 0 ≤ PairKernel.raw B w * e.initialScale :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (h.raw_le _ _ e.property.2.2 0 h.start)
  refine ⟨inverse P.hN (h.sep e 0 h.start) (h.pq e) lg ((h.initial e).trans
    (mul_le_mul_of_nonneg_left he lg.le)),?_⟩
  rw [sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right u (h.pq e).le

theorem radial (h : Facts B w A U P) (he : Light B A μ e) (app : U.Applies e) :
    floor P.N μ (A.A/U.lower) ≤ impact e * e.initialScale := by
  have t := U.lower_bound A.ap A.tp h.setup.n₃ e app
  obtain ⟨G,q',_⟩ := app
  rw [Angles.from_weight G q',Profile.Wscale,q',pulseAmp,one_div,inv_mul_eq_div,
    div_mul_eq_mul_div,div_le_iff₀ (mul_pos A.ap (log_pos_of_three_le h.setup.n₃)),
    mul_comm U.lower,←le_div_iff₀ U.lp] at t
  have lg := mul_pos (div_pos A.ap U.lp) (log_pos_of_three_le h.setup.n₃)
  refine inverse P.hN G.p_pos (h.pq e) lg (t.trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he lg.le)
  change PairKernel.mass B A e * _ / _ ≤ _
  exact le_of_eq (by ring)

theorem aligned (ok : Room w U A K μ P.N) (h : Facts B w A U P)
    (he : Light B A μ e) (app : U.Applies e) (z : Residence.Test P e.left e.right K p Q) :
    floor P.N μ (A.A/U.lower) ≤ K * gain U K * (p*Q) ∧ base μ P.N ≤ p*Q := by
  obtain ⟨m,u⟩ := PairKernel.aligned ok h he app z
  have y := radial h he app
  obtain ⟨t,ht,sp,_⟩ := z.time
  obtain ⟨G,_⟩ := app
  have b : impact e ≤ K*p := (G.minimum t ht).trans sp
  have v := mul_le_mul b m.right (h.pq e).le ((show 0 < impact e from G.p_pos).le.trans b)
  exact ⟨(y.trans v).trans_eq (by ring),u⟩

end
end CoulombR12.TwoDetails
