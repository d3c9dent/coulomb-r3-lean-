import CoulombR12.IntervalDetails.Scale
import CoulombR12.IntervalDetails.Recent

/-! The large-charge estimate with the original radius 5H, plus the 3H restriction for reassignment on the entire small-charge window. -/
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

def factor (A : Graph.Settings) (p : LocalTestParams) (N s t : ℝ) :=
  (if |t-s| ≤ 5*span N p then A.A*Real.log N else 0) + span N p

include reg hit cost big adj off read in
theorem retained (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200))
    (err : error cal A p B.N ≤ span B.N p) (u : d ≤ p.nu)
    (sp : p.a = w.p.a) (room : A.ψ/100 ≤ p.a)
    (loc : |s-centre e| ≤ span n p) :
    charge e f p / Dates.mass F.base A f ≤ factor A p n s t := by
  unfold factor
  by_cases z : |t-s| ≤ 5*span n p
  · rw [ite_eq_left z,←reg.size]
    exact ((div_le_iff₀ (nonzero reg cost big)).mpr (crude reg e f p)).trans
      (le_add_of_nonneg_right (span_pos p B.hN).le)
  rw [ite_eq_right z,zero_add]
  have sep := lt_of_not_ge z
  by_cases iso : Isolated F.base f A.ε
  · rw [←reg.size]
    exact (estimate reg hit cost big adj iso off read fee u loc sep).trans err
  exact le_trans (recent reg cost big read iso sp room loc sep).1
    (recent reg cost big read iso sp room loc sep).2

theorem replace_time (loc : |s-centre e| ≤ span n p) (a : t ∈ window e p) :
    |t-s| ≤ 3*span n p := by
  have z := (abs_sub_le t (centre e) s).trans
    (add_le_add (show |t-centre e| ≤ 2*span n p from a) ((abs_sub_comm _ _).trans_le loc))
  linarith only [z]

theorem replaced (A : Graph.Settings) (loc : |s-centre e| ≤ span n p)
    (a : t ∈ window e p) : A.A*Real.log n ≤ factor A p n s t := by
  have nn : 0 ≤ span n p := by unfold span; positivity
  have z : |t-s| ≤ 5*span n p := by linarith only [replace_time loc a,nn]
  rw [factor,ite_eq_left z]
  exact le_add_of_nonneg_right nn

end
end CoulombR12.IntervalDetails
