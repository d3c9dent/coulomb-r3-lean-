import CoulombR12.Dates.Peak

/-! Uniform time widths chosen before n. The logarithmic cost in the secondary passage still leaves a full factor of four. -/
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

def margin (N d : ℝ) := N^(-d)/16

structure Fees (cal : Calibration B) (M d N : ℝ) : Prop where
  power : 1 ≤ N^d
  mul : errorCost cal * Real.log N^2 * N^(-2*d) ≤ margin N d
  avg : averageCost cal * Real.log N * N^(-(1/3:ℝ)) ≤ margin N d
  rare : tailCost cal * ((N^d)^2)⁻¹ ≤ N^(-d)/8
  fixed : 1 ≤ M
  paid : tailCost cal * (M^2)⁻¹ ≤ 1/200
  tiny : N^(-d) ≤ 1/120

lemma square (hp : 0 < d) (kn : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, K * Real.log N^2 * N^(-2*d) ≤ margin N d := by
  filter_upwards [eventually_log_mul_rpow_small (half_pos hp) kn (by norm_num : (0:ℝ)<1/16),
    eventually_log_mul_rpow_small (half_pos hp) zero_le_one zero_lt_one,
    eventually_ge_atTop (3:ℝ)] with N a b c
  have np : 0 < N := by linarith
  have p := mul_le_mul a b (by positivity [log_pos_of_three_le c]) (by norm_num)
  rw [one_mul,mul_mul_mul_comm,←Real.rpow_add np,show -(d/2)+ -(d/2) = -d by ring,
    mul_one] at p
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_right p (Real.rpow_nonneg np.le (-d)))
    (le_of_eq (show _ = margin N d by unfold margin; ring)))
  rw [mul_assoc (_ * _),←Real.rpow_add np,show -d + -d = -2*d by ring]
  exact le_of_eq (by ring)

theorem fees (cal : Calibration B) (hp : 0 < d) (hu : d < 1/3) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ N : ℝ in atTop, Fees cal M d N := by
  obtain ⟨x,y,z⟩ := costs cal
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (200*tailCost cal)]
    with M m l
  filter_upwards [square hp z,eventually_log_mul_rpow_small (sub_pos.mpr hu) y
    (by norm_num : (0:ℝ)<1/16),Repeat.power (by linarith : -2*d < -d) (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 8) x),eventually_ge_atTop (3:ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_ge_atTop 120)]
    with N p q r n big
  have g : 1 ≤ N := by linarith
  have np := zero_lt_one.trans_le g
  refine ⟨Real.one_le_rpow g hp.le,p,?_,?_,m,?_,?_⟩
  · have l := mul_le_mul_of_nonneg_right q (Real.rpow_nonneg np.le (-d))
    rw [mul_assoc (_ * _),←Real.rpow_add np,show -(1/3-d) + -d = -(1/3:ℝ) by ring] at l
    simpa only [margin,one_div,div_eq_mul_inv,one_mul,mul_comm] using l
  · rw [← Real.rpow_mul_natCast np.le,← Real.rpow_neg np.le,
      show -(d*(↑(2:ℕ):ℝ)) = -2*d by push_cast; ring]
    linarith
  · rw [←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<200)]
    nlinarith
  · rw [Real.rpow_neg np.le,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) big

end
end CoulombR12.Dates
