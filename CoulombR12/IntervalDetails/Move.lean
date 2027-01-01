import CoulombR12.IntervalDetails.Factor
import CoulombR12.Relocate.Cost

/-! Replacement on the positive part of the whole window. Keep the boost ratio until the old graph mass is removed. -/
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

def freshWindow (A : Graph.Settings) (p : LocalTestParams) (e f : LocalEdge B) :=
  window e p ∩ Ioi 0 ∩ Dates.domain A f

theorem fresh_meas (A : Graph.Settings) (p : LocalTestParams) (e f : LocalEdge B) :
    MeasurableSet (freshWindow A p e f) :=
  ((measurable e p).inter measurableSet_Ioi).inter measurableSet_Icc

def newRate (Y : VlasovBackground) (A : Graph.Settings) (p : LocalTestParams) (f : LocalEdge B) :=
  B.N^(10*p.chi)*(A.A * Real.log B.N) / Graph.ratio Y A f B.t₁

include reg off in
theorem into (e : LocalEdge B) (p : LocalTestParams) (i : ℕ) :
    ENNReal.ofReal (B.N^(10*p.chi)*charge e f p) ≤
      Dates.fresh F.base A w i M f (freshWindow A p e f) *
        ENNReal.ofReal (newRate F.base A p f) := by
  let S := freshWindow A p e f
  let r := Graph.ratio F.base A f B.t₁
  have rp : 0 < r := zero_lt_one.trans_le
    (reg.setup.ratio_lb F.base A f ⟨reg.date.le,le_rfl⟩)
  have fin := reg.setup.finite F.base A f B.t₁
  have b : charge e f p ≤ A.A * Real.log B.N * (Dates.physical F.base A f).real S := by
    let := (reg.setup.omega F.base A f).finite
    have sub : window e p ∩ Ioi 0 ⊆ S ∪ (Dates.domain A f)ᶜ :=
      fun x m => (em (x ∈ Dates.domain A f)).imp (fun h => ⟨m,h⟩) id
    have g := (measureReal_mono (μ:=Dates.physical F.base A f) sub).trans
      (measureReal_union_le _ _)
    rw [Dates.domain_full reg.setup F.base A f,add_zero] at g
    rw [physical reg.setup.h0 e f p A.Tbar]
    exact (paid reg f _).trans (mul_le_mul_of_nonneg_left g
      (mul_nonneg A.ap.le (Real.log_nonneg reg.jump.one)))
  rw [Dates.fresh,ite_eq_right off]
  conv_rhs => lhs;rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  change _ ≤ (Graph.law F.base A f B.t₁).real S * (_ / r)
  rw [reg.restricted off]
  refine (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg B.hN.le _)).trans_eq ?_
  change _ = r * _ * _
  field_simp

include reg in
theorem original (i : ℕ) :
    Dates.fresh F.base A w i M f univ = ENNReal.ofReal (Graph.total F.base A f B.t₁) ∧
    0 < Graph.total F.base A f B.t₁ :=
  ⟨Chords.clock_total reg.toSchedule f i,reg.setup.total_pos F.base A f ⟨reg.date.le,le_rfl⟩⟩

end
end CoulombR12.IntervalDetails
