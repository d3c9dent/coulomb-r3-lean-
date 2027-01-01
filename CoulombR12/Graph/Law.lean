import CoulombR12.Graph.Weights

/-! Total domination and normalized laws. Only on unmarked edges
does domination extend to all time sets. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Graph
open Marks Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}
open Individual
variable {ζ κ ξ α δ m z W : ℝ}
variable {Λ : Finset ℝ} {ν ε x : ℝ}
variable {r₀ : Settings} {E : Set ℝ}

namespace Setup
variable (H : Setup P)
include H

theorem real_le (B : VlasovBackground) (r : Settings) (e : LocalEdge P)
    (ht : t ≤ P.t₁) : realMass B r e t ≤ weight e B.T r.Tbar r.A := by
  let := (H.omega B r e).finite
  rw [← H.real_end B r e]
  exact measureReal_mono (Iic_subset_Iic.mpr ht)

theorem saved (h : Before B P r₀.Tbar r₀.A r₀.ψ r₀.ε Λ)
    (tag : marked B r₀.ψ e) : weight e B.T r₀.Tbar r₀.A ≤ budget B r₀.ψ e := by
  rw [budget,le_div_iff₀ (H.pos e),mul_comm]
  refine (h.marked_bound tag).1.trans (Real.rpow_le_rpow_of_exponent_le
    (by linarith [H.n₃]) ?_)
  unfold inflation
  exact le_mul_of_one_le_left (by positivity [r₀.pp]) (by
    linarith [Nat.cast_nonneg (α:=ℝ) (count B.T (cell B.T B.L0))])

theorem dominates (h : Before B P r₀.Tbar r₀.A r₀.ψ r₀.ε Λ)
    (e : LocalEdge P) (ht : t ≤ P.t₁) :
    realMass B r₀ e t ≤ total B r₀ e t := by
  unfold total
  split
  next tag => exact (H.real_le B r₀ e ht).trans (H.saved h tag)
  · exact retain ..

theorem physical (h : Before B P r₀.Tbar r₀.A r₀.ψ r₀.ε Λ) (e : LocalEdge P) :
    weight e B.T r₀.Tbar r₀.A ≤ total B r₀ e P.t₁ :=
  (H.real_end B r₀ e).symm.le.trans (H.dominates h e le_rfl)

theorem tagged (tag : marked B r₀.ψ e) (t : ℝ) (E : Set ℝ) :
    (law B r₀ e t).real E = budget B r₀.ψ e / B.T * volume.real (E ∩ Icc 0 B.T) := by
  rw [law,ite_eq_left tag,uniform_apply B.hT (H.allot B _ e).le]

theorem stamp (tag : marked B r₀.ψ e) (t : ℝ) (i : Fin (blockCount P.N)) :
    (law B r₀ e t).real (bin B.T H.n₃ i) =
      budget B r₀.ψ e / (blockCount P.N:ℝ) := by
  rw [law,ite_eq_left tag,uniform_stamp B.hT (H.allot B _ e).le]

theorem plain (off : ¬marked B r₀.ψ e) (ht : t ∈ Icc 0 P.t₁) (E : Set ℝ) :
    (law B r₀ e t).real E =
      ratio B r₀ e t * PrefixMass.mass (e.omega B.T r₀.Tbar r₀.A) E t := by
  rw [law,ite_eq_right off,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal
    (zero_le_one.trans (H.ratio_lb B r₀ e ht)),measureReal_restrict_apply' measurableSet_Iic,
    inter_comm,PrefixMass.mass]

theorem larger (off : ¬marked B r₀.ψ e) (ht : t ∈ Icc 0 P.t₁) (E : Set ℝ) :
    PrefixMass.mass (e.omega B.T r₀.Tbar r₀.A) E t ≤ (law B r₀ e t).real E := by
  rw [H.plain off ht E]
  exact le_mul_of_one_le_left measureReal_nonneg (H.ratio_lb B r₀ e ht)

theorem actual (B : VlasovBackground) (r : Settings) (e : LocalEdge P) (ht : t ∈ Icc 0 P.t₁) :
    (law B r e t).real univ = total B r e t := by
  by_cases tag : marked B r.ψ e
  · rw [law,total,ite_eq_left tag,ite_eq_left tag,uniform_total B.hT (H.allot B _ e).le]
  rw [H.plain tag ht,PrefixMass.mass,inter_univ,total,ite_eq_right tag,ratio]
  exact div_mul_cancel₀ _ (H.prefix_pos B r e ht).ne'

theorem normalized (off : ¬marked B r₀.ψ e) (ht : t ∈ Icc 0 P.t₁) (E : Set ℝ) :
    (law B r₀ e t).real E / (law B r₀ e t).real univ =
      PrefixMass.mass (e.omega B.T r₀.Tbar r₀.A) E t / realMass B r₀ e t := by
  have p := H.prefix_pos B r₀ e ht
  have a := H.total_pos B r₀ e ht
  rw [total,ite_eq_right off] at a
  rw [H.actual B r₀ e ht,H.plain off ht E,total,ite_eq_right off,ratio]
  field_simp

end Setup
end Passages.Graph
end
end CoulombR12
