import CoulombR12.IntervalDetails.Weight

/-! A large D* alone yields the absolute physical mass and the primary height bounds. The estimates in this module do not require a second cutoff on D*. -/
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

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)

include reg in
lemma paid (f : LocalEdge B) (U : Set ℝ) :
    (f.dStar A.Tbar).real U ≤ A.A * Real.log B.N * (Dates.physical F.base A f).real U := by
  have y := Relocate.D_bound reg.toSchedule f U
  rwa [←reg.size] at y

include reg cost big in
theorem mass : B.N^(-A.ψ/100) ≤ Dates.mass F.base A f := by
  have a := le_trans (paid reg f univ)
    (mul_le_mul_of_nonneg_right cost.logs measureReal_nonneg)
  have l : p.chi ≤ A.ψ/200 := by
    unfold LocalTestParams.chi
    linarith only [cost.narrow,A.pp]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos B.hN p.chi)
  rw [←Real.rpow_add B.hN]
  refine (Real.rpow_le_rpow_of_exponent_le reg.jump.one (by linarith only [l] :
    p.chi + -A.ψ/100 ≤ -A.ψ/200)).trans (big.le.trans a)

include reg cost big in
lemma nonzero : 0 < Dates.mass F.base A f := (Real.rpow_pos_of_pos B.hN _).trans_le (mass reg cost big)

include reg cost big in
theorem height (iso : Isolated F.base f A.ε) :
    B.N^(-A.ψ/100) ≤ primary f := by
  obtain ⟨G,q,c,_,x,t,l,_,_⟩ := reg.cert f iso
  have bd := (G.DStar_mass A.tp).2
  have k : G.K₃ = cal.K3 := (constants G t l c).2
  rw [k,c,x] at bd
  rw [show primary f = G.Dscale by rw [G.peak_eq,q];rfl]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos B.hN (A.ψ/200))
  rw [←Real.rpow_add B.hN,show A.ψ/200 + -A.ψ/100 = -A.ψ/200 by ring]
  exact (big.le.trans bd).trans (mul_le_mul_of_nonneg_right cost.upper G.Dscale_pos.le)

include reg cost big in
lemma centred (off : ¬Marks.marked F.base A.ψ f) (iso : Isolated F.base f A.ε) : Dates.centred F.base A f := by
  refine ⟨iso,height reg cost big iso,?_⟩
  have z := mass reg cost big
  refine (Real.rpow_le_rpow_of_exponent_le reg.jump.one
    (show -(1/10:ℝ) ≤ -A.ψ/100 by linarith [cost.psi])).trans (z.trans ?_)
  have t : B.t₁ ∈ Icc 0 B.t₁ := right_mem_Icc.mpr reg.date.le
  rw [Graph.total,ite_eq_right off]
  exact (reg.setup.real_end F.base A f).symm.trans_le
    ((one_le_div (reg.setup.prefix_pos F.base A f t)).mp (reg.setup.ratio_lb F.base A f t))

end
end CoulombR12.IntervalDetails
