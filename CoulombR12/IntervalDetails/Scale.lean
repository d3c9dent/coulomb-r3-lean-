import CoulombR12.IntervalDetails.Isolated
import CoulombR12.OrdinaryPins.Margin

/-! Uniform little-o estimate for the isolated tail divided by the width of the interval. Logarithmic factors are kept in the majorant. -/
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
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

open Asymptotics

def error {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings) (p : LocalTestParams)
    (N : ℝ) :=
  first b A * Real.log N * N^((-(2/5:ℝ)+p.nu)*2) + b.K3 * N^(-3*A.ψ/200)

theorem vanish {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings)
    (u : p.nu < A.ψ/10^8) :
    (fun n : ℕ => error b A p n) =o[atTop] (fun n : ℕ => span n p) := by
  have a : (-(2/5:ℝ)+p.nu)*2 < -p.nu := by linarith [(IntervalTail.exp_bound p).1]
  have v : -3*A.ψ/200 < -p.nu := by linarith only [u,A.pp]
  simpa only [error,Real.rpow_one,span] using
    (OrdinaryPins.small a (first b A) 1).add (OrdinaryPins.term v b.K3)

theorem payable {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings)
    (u : p.nu < A.ψ/10^8) :
    ∀ᶠ n : ℕ in atTop, coefficient b A * Real.log n ≤ (n:ℝ)^(A.ψ/200) ∧
      error b A p n ≤ span n p := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (logarithm b A),
    (vanish b A u).bound zero_lt_one] with n g h
  rw [one_mul,Real.norm_of_nonneg (show 0 ≤ span n p by unfold span; positivity)] at h
  exact ⟨g,(Real.le_norm_self _).trans h⟩

include reg hit cost big adj iso off read in
theorem estimate (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200))
    (u : d ≤ p.nu) (loc : |s-centre e| ≤ span n p) (sep : 5*span n p < |t-s|) :
    charge e f p / Dates.mass F.base A f ≤ error cal A p B.N := by
  have i := isolated reg hit cost big adj iso off read fee u loc sep
  have y := width reg hit cost big adj iso fee
  have l := Real.log_pos (show 1 < B.N by linarith [reg.setup.n₃])
  have a : 0 ≤ duration f := by
    obtain ⟨G,q,_⟩ := reg.cert f iso
    exact G.h_pos.le.trans_eq (width_eq G q)
  refine i.trans (add_le_add (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (first_pos cal A).le l.le))
    (mul_le_mul_of_nonneg_left (residue reg cost big iso off) cal.pos3.le))
  rw [←reg.size,span,show -(2/5:ℝ)+p.nu=-(2/5:ℝ)- -p.nu by ring,Real.rpow_mul B.hN.le,Real.rpow_sub B.hN,
    Real.rpow_two]
  exact pow_le_pow_left₀ (by positivity [B.hN]) (div_le_div_of_nonneg_right y
    (by positivity [B.hN])) 2

end
end CoulombR12.IntervalDetails
