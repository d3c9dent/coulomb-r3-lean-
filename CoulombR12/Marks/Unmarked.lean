import CoulombR12.Marks.Dates

/-! Deterministic consequences of the three unmarked tests at the
common stopping time. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace Passages.Marks
open Angles
variable {N K c s u v p Q τ a b L C R D U V A T Tbar A₀ β γ ψ t ℓ r M : ℝ}
    {n : ℕ} {P : GroupSystem n} {B : VlasovBackground} {i j : Fin n}
    {Ω : Type*} [MeasurableSpace Ω] {S : CharacteristicSample B n Ω} {w : Ω}
variable {cal : Calibration B} {e : LocalEdge P}
    {G : Profile P i j} {d : ℝ}

/-- Bounds available in the absence of a strict crossing, including
the convention at the first possible positive lag. -/
structure Off (e : LocalEdge P) (T Tbar A ψ ℓ : ℝ) : Prop where
  first : P.N^(ψ/2) < e.initialScale * weight e T Tbar A ∨ ¬low e T Tbar A (ψ/2) →
    secondary e ℓ ≤ P.N^(-ψ/40)
  second : primary e * secondary e ℓ ≤ P.N^(ψ/1000)
  third : ¬low e T Tbar A (ψ/2) →
    primary e * Mixed.remote P.t₁ ℓ (secondary e ℓ) ≤ P.N^(-4*(ψ/1000))

namespace Supply
variable (m : Supply cal β γ A C ψ P.N n) (H : Data B S w s P β γ A C Tbar)
include m H

theorem no_two (ok : ordinary ψ e) (off : ¬marked B ψ e)
    (ap : cal.Applies e) (o : Off e B.T Tbar A ψ (cell B.T B.L0)) :
    secondary e (cell B.T B.L0) ≤ P.N^(-ψ/40) := by
  by_contra h
  have x := not_or.mp (mt o.first h)
  have a := not_not.mp x.2
  have b := le_of_not_gt x.1
  obtain ⟨F,q,_,_,_,_,l,_,_⟩ := ap
  have y : P.N^(-ψ/40) < F.ss := by
    unfold Profile.ss
    rw [q,l]
    exact lt_of_not_ge h
  obtain ⟨t,ht,u,hu,d,r⟩ := F.second_peak ((Real.rpow_pos_of_pos P.hN _).trans y)
  have i := le_min_iff.mp (y.le.trans_eq r.symm)
  rw [q] at i
  have g := single ok off (m.many H a b ht i.1) (m.many H a b hu i.2)
  rw [l] at d
  linarith [(cell_spec B.hT B.hL0).1]

theorem facts (ok : ordinary ψ e) (off : ¬marked B ψ e)
    (ap : cal.Applies e) (o : Off e B.T Tbar A ψ (cell B.T B.L0)) :
    Mixed.Inputs.Facts e ψ (cell B.T B.L0) (touch B ψ e) := by
  have h := m.no_two H ok off ap o
  refine ⟨h,o.second,fun a => ?_⟩
  by_cases j : low e B.T Tbar A (ψ/2)
  · exact Or.inr (m.primary_hit H j ap h a)
  · exact Or.inl (o.third j)

end Supply
end Passages.Marks
end
end CoulombR12
