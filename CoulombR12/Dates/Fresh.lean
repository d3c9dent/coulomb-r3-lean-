import CoulombR12.Dates.Ready

/-! The new law preserves the full edge weight exactly, including a Dirac mass on every paired edge. -/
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

open Sync
def fresh (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (M : ℝ) (e : LocalEdge P) : Measure ℝ :=
  if marked B u.ψ e then ENNReal.ofReal (Graph.budget B u.ψ e) •
    (if block B u r l e then Measure.dirac 0 else timeLaw29 (physical B u e) (band e M))
  else law B u e P.t₁

def pass (B : VlasovBackground) (u : Settings) (d M : ℝ) (e : LocalEdge P) :=
  band e M ∩ domain u e ∩ (failure B u d e)ᶜ

variable {l : ℕ}
include h in
theorem pass_meas (B : VlasovBackground) (u : Settings) (d M : ℝ) (e : LocalEdge P) :
    MeasurableSet (pass B u d M e) :=
  ((band_meas ..).inter measurableSet_Icc).inter (failure_meas h B u d e).compl

include h in
theorem fresh_finite (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (l : ℕ) (M : ℝ) (e : LocalEdge P) : IsFiniteMeasure (fresh B u r l M e) := by
  let _ := (h.omega B u e).finite
  unfold fresh
  split
  · split <;> exact ⟨by rw [smul_apply,smul_eq_mul,measure_univ]; finiteness⟩
  exact h.finite ..

variable (s : Schedule cal u p d M P)
include s in
theorem fresh_total (e : LocalEdge P) (r : Coordinates.Range) (l : ℕ) :
    law B u e P.t₁ univ = fresh B u r l M e univ := by
  let _ := (s.setup.omega B u e).finite
  let _ := s.setup.finite B u e P.t₁
  unfold fresh
  split
  next tag =>
    have g := s.setup.actual B u e ⟨s.date.le,le_rfl⟩
    rw [Graph.total,ite_eq_left tag] at g
    symm
    split <;> rw [smul_apply,smul_eq_mul,measure_univ,mul_one,←g,
      measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

theorem zero_pay (tag : block B u r l e) (M : ℝ) :
    (fresh B u r l M e).real univ ≤ 40 * (fresh B u r l M e).real {0} := by
  rw [fresh,ite_eq_left tag.1,ite_eq_left tag,measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply,probReal_univ,measureReal_def,
    Measure.dirac_apply_of_mem (mem_singleton 0),ENNReal.toReal_one]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

lemma conditional [IsFiniteMeasure μ] {V : Set ℝ}
    (meas : MeasurableSet U) (hp : 0 < μ.real univ) (small : μ.real Uᶜ ≤ μ.real univ/100)
    (cost : μ.real Vᶜ ≤ μ.real univ/120) (c : ℝ) :
    (ENNReal.ofReal c • timeLaw29 μ U).real univ ≤
      40 * (ENNReal.ofReal c • timeLaw29 μ U).real V := by
  have a := (measureReal_mono (μ:=μ) (show univ ⊆ U ∪ Uᶜ by simp)).trans
    (measureReal_union_le _ _)
  have b := (measureReal_mono (μ:=μ) (show U ⊆ U ∩ V ∪ Vᶜ from
    fun t ht => (em (t ∈ V)).imp (fun h => ⟨ht,h⟩) id)).trans (measureReal_union_le _ _)
  have pp : 0 < μ.real U := by linarith
  have z := congrArg ENNReal.toReal (Pins.times_cond μ meas V)
  rw [ENNReal.toReal_mul] at z
  change μ.real U * (timeLaw29 μ U).real V = μ.real (U ∩ V) at z
  have l : (timeLaw29 μ U).real univ ≤ 40 * (timeLaw29 μ U).real V := by
    rw [probReal_univ]
    apply le_of_mul_le_mul_left _ pp
    linarith
  rw [measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,mul_left_comm (40:ℝ)]
  exact mul_le_mul_of_nonneg_left l ENNReal.toReal_nonneg

end
end CoulombR12.Dates
