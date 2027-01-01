import CoulombR12.Dates.Fresh

/-! The conditioning set has positive physical mass. Requiring the point scale in the conditioned law costs at most a factor forty. -/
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
variable {l : ℕ} (s : Ready cal u p Λ d M P)
include s

theorem substantial (sep : Separate B u ν e) (le : d ≤ ν) :
    mass B u e / 2 ≤ (physical B u e).real (band e M) := by
  let _ := (s.setup.omega B u e).finite
  have h := s.central sep le
  rw [measureReal_compl (band_meas ..)] at h
  have nn : 0 ≤ mass B u e := measureReal_nonneg
  unfold mass at *
  linarith

theorem separate_pay (sep : Separate B u ν e) (le : d ≤ ν)
    (out : ¬block B u r l e) :
    (fresh B u r l M e).real univ ≤
      40 * (fresh B u r l M e).real (pass B u d M e) := by
  let _ := (s.setup.omega B u e).finite
  have hp := s.setup.prefix_pos B u e ⟨s.date.le,le_rfl⟩
  rw [s.setup.real_end B u e] at hp
  change 0 < mass B u e at hp
  let V := domain u e ∩ (failure B u d e)ᶜ
  have small : (physical B u e).real Vᶜ ≤ mass B u e / 120 := by
    unfold V
    rw [compl_inter,compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    rw [domain_full s.setup,zero_add]
    have k := mul_le_mul_of_nonneg_right s.paid.tiny hp.le
    linarith [s.point e]
  have equal : pass B u d M e = band e M ∩ V := inter_assoc _ _ _
  have g := conditional (band_meas e M) hp (s.central sep le) small (Graph.budget B u.ψ e)
  have a : 0 < (physical B u e).real (band e M) := (half_pos hp).trans_le (substantial s sep le)
  have sub : timeLaw29 (physical B u e) (band e M) (band e M ∩ V) =
      timeLaw29 (physical B u e) (band e M) V := by
    have nz : physical B u e (band e M) ≠ 0 := by
      intro z
      simp [measureReal_def,z] at a
    rw [timeLaw29,ite_eq_right nz,ProbabilityTheory.cond_apply (band_meas ..),
      ProbabilityTheory.cond_apply (band_meas ..),←inter_assoc,inter_self]
  rw [fresh,ite_eq_left sep.tag,ite_eq_right out,equal]
  simpa only [measureReal_def,smul_apply,smul_eq_mul,sub] using g

end
end CoulombR12.Dates
