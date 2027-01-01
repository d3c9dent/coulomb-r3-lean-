import CoulombR12.QuantileDetails.Low

/-! Exact high-pulse powers in both the spread and the good-times argument. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.QuantileDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1 Outer
open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}
open Moments
variable (w : Lane cal u r Λ d M l P)
variable {C A' : Finset (Sym2 (Fin n))} {j₁ i₁ : Sym2 (Fin n)}
    {S : Set (Sym2 (Fin n))} {Δ : ℝ} {U V' : Set ℝ}

/-- Squaring gives the exact average-impulse exponent, with no
loss to the weaker N^(-1/3). -/
lemma product_bound (F : Profile P i₀ j') (h : P.N^(-(ψ/100)) ≤ F.Dscale) :
    F.p * F.Q ≤ P.N^(-1/2+ψ/200) := by
  have np := P.hN
  have pp := F.p_pos
  have qp := F.hQ
  have w : F.p^2 * F.Q ≤ P.N^(ψ/100)/P.N := by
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
  exact le_of_eq (congrArg (fun y : ℝ => P.N^y) (by push_cast; ring))

include s in
theorem high (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (hi : P.N^(-u.ψ/100) ≤ primary e) :
    impact e * e.initialScale ≤ P.N^(-1/2+u.ψ/200) ∧
    secondary e (cell B.T B.L0) ≤ P.N^(-3*u.ψ/200)*primary e := by
  constructor
  · obtain ⟨F,q,_⟩ := s.cert e iso
    have z : F.Dscale = primary e := by rw [F.peak_eq,q];rfl
    rw [← q]
    exact product_bound F (by rw [z,←neg_div]; exact hi)
  · refine (s.facts e off iso).cap.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg P.hN.le _))
    rw [←Real.rpow_add P.hN]
    exact le_of_eq (congrArg (fun y : ℝ => P.N^y) (by ring))

end
end CoulombR12.QuantileDetails
