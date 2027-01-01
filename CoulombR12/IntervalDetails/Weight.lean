import CoulombR12.IntervalDetails.Window
import CoulombR12.IntervalTail.Main

/-! All four simultaneous consequences of the interval hit at its listed exponent, including the lower bound N^(-3χ) on the angle. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

include reg hit cost in
theorem angle_lower : B.N^(-3*p.chi) ≤ angle e := by
  obtain ⟨G,q,_⟩ := reg.cert e hit.iso
  have q₀ := G.hQ.trans_eq q
  have np := B.hN
  have z := IntervalTail.major reg hit cost
  have eq : primary e = B.N * e.initialScale^3 * angle e^2 := by
    rw [show primary e = G.Dscale by rw [G.peak_eq,q];rfl,G.Dscale_eq,
      ←from_weight G q,q]
    ring
  rw [eq] at z
  have pos : 0 < angle e := by
    rw [←theta_eq G q,pulseTheta]
    positivity [G.hQ,G.p_pos]
  apply le_of_sq_le_sq _ pos.le
  apply le_of_mul_le_mul_left _ (show 0 < B.N*e.initialScale^3 by positivity)
  refine le_trans ?_ z
  rw [←Real.rpow_mul_natCast np.le,mul_right_comm B.N]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ = B.N^(1 + (-3*p.chi)*((2:ℕ):ℝ)) := by rw [Real.rpow_add np,Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le reg.jump.one (by push_cast; linarith [p.chi_pos])

include reg hit cost in
theorem intervalweight :
    B.N^(1-4*p.chi) * e.initialScale^2 ≤ Dates.mass F.base A e ∧
    B.N^(-3*p.chi) ≤ angle e ∧
    (∀ f, e.Adj f → Dates.mass F.base A f ≤ B.N^p.lamStar) ∧
    duration e ≤ B.N^(-3*p.nu+3*p.chi) := by
  refine ⟨?_,angle_lower reg hit cost,?_,?_⟩
  · rw [reg.size];exact hit.high
  · intro f a;rw [reg.size];exact hit.low f a
  rw [reg.size];exact hit.width

end
end CoulombR12.IntervalDetails
