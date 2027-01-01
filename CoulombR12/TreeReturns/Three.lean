import CoulombR12.TreeReturns.Tall

/-! Uniform P/Q bound in all three high branches, using the physical deflection cap for P-plus and the excluded low-pair case only for P-minus. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TreeReturns
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open Asymptotics
open CoulombR12.Tree (μ₁)
open Returns.Chart (multiplier)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Scales.levels
variable {n J₀ : ℕ} {N a b x y v τ ξ δ j h r R L K C β ψ T Tbar A ℓ Q G M ε : ℝ}
    {P : GroupSystem n} {e : LocalEdge P} {w : Coordinates.Range}

def Excludes (N Q a ψ j : ℝ) :=
  j = a+4*(ψ/1000) → N^(a+(ψ/2)/10) ≤ effective N Q

theorem reserve (nn : 1 ≤ N) (pp : 0 < ψ) (row : Row a b ψ j δ)
    (sp : N^(30*ψ) ≤ effective N Q)
    (height : N^a ≤ K * effective N Q) (none : Excludes N Q a ψ j) :
    N^(max 0 j+ψ/1000) ≤ max 1 K * effective N Q := by
  have t : 0 ≤ effective N Q := (Real.rpow_nonneg (zero_le_one.trans nn) _).trans sp
  have u := sp.trans (le_mul_of_one_le_left t (le_max_left 1 K))
  rcases max_choice 0 j with g|g
  · exact (Real.rpow_le_rpow_of_exponent_le nn (by linarith only [g,pp])).trans u
  rw [g]
  rcases row with ⟨rfl,_,_⟩|⟨rfl,_⟩|⟨rfl,_,_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le nn (by linarith only [pp])).trans u
  · rw [sub_add_cancel]
    exact height.trans (mul_le_mul_of_nonneg_right (le_max_right ..) t)
  · refine (Real.rpow_le_rpow_of_exponent_le nn ?_).trans ((none rfl).trans
      (le_mul_of_one_le_left t (le_max_left ..)))
    linarith only [pp]

theorem actual {B : VlasovBackground} {cal : Calibration B} {S : Graph.Settings}
    (nn : 1 ≤ P.N) (off : ¬Marks.marked B S.ψ e) (app : cal.Applies e)
    (row : Row a b S.ψ j δ) (height : P.N^a ≤ 2 * primary e)
    (none : Excludes P.N e.initialScale a S.ψ j) :
    P.N^(max 0 j+S.ψ/1000) ≤ max 1 (2*cal.theta^2) * effective P.N e.initialScale := by
  refine reserve nn S.pp row (PinForceDetails.pair S off).le ?_ none
  obtain ⟨f,q,_,_,_,_,_,h,_⟩ := app
  rw [show primary e = f.Dscale by rw [f.peak_eq,q];rfl] at height
  rw [mul_assoc,←q]
  exact height.trans (mul_le_mul_of_nonneg_left (f.deflection h) (by norm_num))

theorem relative (np : 0 < N) (qp : 0 < Q) (cn : 0 ≤ C)
    (m : N^(max 0 j+ξ) ≤ max 1 K * effective N Q) :
    radiusAt N Q C j / Q ≤ C*Real.sqrt (max 1 K) * N^(-ξ/2) := by
  have mp : 0 < effective N Q := by unfold effective;positivity
  have u : N^(max 0 j/2) ≤ Real.sqrt (max 1 K) * Real.sqrt (effective N Q) * N^(-ξ/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt mp.le,
      ←Real.rpow_mul_natCast np.le,←Real.rpow_mul_natCast np.le]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right m (Real.rpow_nonneg np.le _))
    rw [←Real.rpow_add np]
    exact le_of_eq (by congr 1;ring)
  rw [radiusAt,radius_res np qp,div_le_iff₀ qp]
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ C*(Q / Real.sqrt (effective N Q)))).trans_eq ?_
  have := Real.sqrt_pos.mpr mp
  field_simp

end
end CoulombR12.TreeReturns
