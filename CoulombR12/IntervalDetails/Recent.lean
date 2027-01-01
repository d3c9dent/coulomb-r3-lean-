import CoulombR12.IntervalDetails.Large

/-! In the nonisolated branch the recent-time window is disjoint from the full charge window. Keep the exact exponent -1/1000+a before absorbing it. -/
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

include reg in
theorem crude (e f : LocalEdge B) (p : LocalTestParams) :
    charge e f p ≤ A.A * Real.log B.N * Dates.mass F.base A f := by
  let := (reg.setup.omega F.base A f).finite
  have lp := Real.log_pos (show 1 < B.N by linarith [reg.setup.n₃])
  rw [physical reg.setup.h0 e f p A.Tbar]
  exact (paid reg f _).trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (μ:=Dates.physical F.base A f) (subset_univ _)) (by positivity [A.ap]))

include reg cost big read in
theorem recent (no : ¬Isolated F.base f A.ε)
    (sp : p.a = w.p.a) (room : A.ψ/100 ≤ p.a)
    (loc : |s-centre e| ≤ span n p) (sep : 5*span n p < |t-s|) :
    charge e f p / Dates.mass F.base A f ≤ A.A*Real.log B.N*B.N^(-1/1000+p.a) ∧
    A.A*Real.log B.N*B.N^(-1/1000+p.a) ≤ span n p := by
  have j : Dates.recent F.base A w.p f :=
    ⟨no,lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le reg.jump.one
      (by linarith only [sp,room] : -w.p.a/2 ≤ -A.ψ/200)) big⟩
  have z := (reg.close f j).bound
  have k := read.recentTime j
  have sub : window e p ∩ Ioi 0 ⊆ (Dates.neighbourhood F.base A f)ᶜ := by
    intro x hx g
    have l := far loc sep hx.1
    rw [←reg.size] at l
    have u : B.N^(-(3/100:ℝ)) ≤ span B.N p := Real.rpow_le_rpow_of_exponent_le reg.jump.one
      (by linarith only [(IntervalTail.exp_bound p).1])
    exact l.not_ge (abs_le.mpr (by constructor <;> linarith only [g.1,g.2,k.1,k.2,u]))
  let := (reg.setup.omega F.base A f).finite
  have np := B.hN
  have lp := Real.log_pos (show 1 < B.N by linarith [reg.setup.n₃])
  constructor
  · rw [physical reg.setup.h0 e f p A.Tbar]
    have weight : B.N^(-p.a) ≤ Dates.mass F.base A f :=
      (Real.rpow_le_rpow_of_exponent_le reg.jump.one (by linarith only [room] :
        -p.a ≤ -A.ψ/100)).trans (mass reg cost big)
    refine (div_le_iff₀ (nonzero reg cost big)).mpr ((paid reg f _).trans ?_)
    have h := (measureReal_mono (μ:=Dates.physical F.base A f) sub).trans z
    refine (mul_le_mul_of_nonneg_left h (by positivity [A.ap] :
      0 ≤ A.A*Real.log B.N)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left weight (by positivity [A.ap]))
    rw [mul_assoc (A.A*Real.log B.N),←Real.rpow_add np,add_neg_cancel_right,neg_div]
  rw [←reg.size]
  refine (mul_le_mul_of_nonneg_right cost.logs (Real.rpow_nonneg np.le _)).trans ?_
  rw [←Real.rpow_add np]
  exact Real.rpow_le_rpow_of_exponent_le reg.jump.one (by
    unfold LocalTestParams.chi
    linarith only [(IntervalTail.exp_bound p).2,p.hnu_pos,p.hnu_lt,p.a_eq,p.hlam_pos])

end
end CoulombR12.IntervalDetails
