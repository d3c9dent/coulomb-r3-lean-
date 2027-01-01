import CoulombR12.QuantileDetails.Products

/-! Relative tail at N^d with the three exponents from the manuscript. -/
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

include s in
/-- Three terms at the actual power window. Same decomposition as
Dates.relative, retaining distinct errors until normalization. -/
theorem normalized (off : ¬marked B u.ψ e) (iso : Isolated B e u.ε)
    (hi : P.N^(-u.ψ/100) ≤ primary e) (dp : 0 ≤ d) :
    (physical B u e).real (band e (P.N^d))ᶜ / Dates.mass B u e ≤
      tailCost cal * P.N^(-2*d) +
      averageCost cal * Real.log P.N * P.N^(-1/2+u.ψ/200) +
      errorCost cal * Real.log P.N^2 * P.N^(-3*u.ψ/200) := by
  have app := s.cert e iso
  have hn := s.setup.n₃
  have mp := Real.one_le_rpow s.jump.one dp
  have pos : 0 < Dates.mass B u e := (s.setup.omega B u e).pos
  have hx := high s off iso hi
  obtain ⟨F,q,f,c,w,t,g,_,_⟩ := s.cert e iso
  obtain ⟨i,j⟩ := constants F t g f
  have nn := log_pos_of_three_le hn
  have x := mul_le_mul_of_nonneg_left hx.2
    (mul_nonneg (costs cal).2.2 (sq_nonneg (Real.log P.N)))
  rw [←mul_assoc] at x
  have v := relative_error u hn (by positivity [(costs cal).2.2,P.hN]) app x F q w g j
  have z := F.weightMeasure_tail B.hT u.tp u.ap hn (F.law.st.trans_eq t) mp
  have zeq : (band e (P.N^d))ᶜ = {x | P.N^d * F.h < |x-F.tau|} := by
    ext x
    simp only [band,mem_compl_iff,mem_ofPred_eq,width_eq F q,not_le]
    rfl
  have full : Dates.mass B u e = P.totalWeight e.left e.right B.T u.A :=
    P.pulseWeightMeasure_real_univ _ _ F.h0 F.hsim F.hsep B.hT u.tp u.ap hn (F.law.st.trans_eq t)
  have eq : F.qFactor = cal.qf := by unfold Profile.qFactor Calibration.qf; rw [w]
  have pow : P.N^(-2*d) = ((P.N^d)^2)⁻¹ := by
    rw [show -2*d = -(d*((2:ℕ):ℝ)) by push_cast;ring, Real.rpow_neg P.hN.le,
      Real.rpow_mul_natCast P.hN.le]
  dsimp only at z
  rw [div_le_iff₀ pos,zeq,pow,add_mul]
  apply z.trans
  rw [w,f,c,eq,i,←full,q]
  apply add_le_add _ v
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hx.1 (mul_nonneg (costs cal).2.1 nn.le))

end
end CoulombR12.QuantileDetails
