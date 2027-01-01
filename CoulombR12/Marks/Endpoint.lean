import CoulombR12.Marks.Before

/-! Derivation of U₁–U₃ on a genuine physical prefix. U₃ uses the
effective secondary only in the deterministic integral estimate. -/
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
open Individual
variable {Λ : Finset ℝ} {ν ε x : ℝ}

namespace Before
variable (h : Before B P Tbar A ψ ε Λ)
include h

theorem unmarked (hp : IsPhysicalSystem B S w s P)
    (iso : Isolated B e ε) (off : ¬marked B ψ e)
    (ap : cal.Applies e) (m : Jump cal Λ ψ P.N) :
    Off e B.T Tbar A ψ (cell B.T B.L0) := by
  rcases le_or_gt P.t₁ (cell B.T B.L0) with l|l
  · refine ⟨fun _ => m.secondary_cap ap off l, (early ap l).2.trans m.pair,fun _ => ?_⟩
    rw [Mixed.remote,ite_eq_right (not_lt.mpr l),mul_zero]
    exact (Real.rpow_pos_of_pos P.hN _).le
  have a (v : ℝ) (g : v ∈ Ico 0 P.t₁) : ¬noMark e B.T Tbar A ψ (cell B.T B.L0) v :=
    fun y => h.no v g e (Or.inr ⟨off,
      (signal_mono hp e g.1 g.2.le le_rfl).trans iso,y⟩)
  have x := h.second_left e l
  have y := (h.peak_left e).mul x
  constructor
  · intro b
    by_contra! r
    obtain ⟨v,g,p,q⟩ := (h.before.and ((h.crossing b).and (x.eventually_const_lt r))).exists
    exact a v g (Or.inl ⟨p,q.le⟩)
  · by_contra! r
    obtain ⟨v,g,p⟩ := (h.before.and (y.eventually_const_lt r)).exists
    exact a v g (Or.inr (Or.inl p.le))
  · intro b
    rw [Mixed.remote,ite_eq_left l]
    by_contra! r
    obtain ⟨v,g,p,q⟩ := (h.before.and ((h.adjacent b).and (y.eventually_const_lt r))).exists
    exact a v g (Or.inr (Or.inr ⟨p,q.le⟩))

theorem facts (H : Data B S w s P β γ A C Tbar)
    (m : Jump cal Λ ψ P.N) (g : Supply cal β γ A C ψ P.N n)
    (ok : ordinary ψ e) (off : ¬marked B ψ e)
    (iso : Isolated B e ε) (ap : cal.Applies e) :
    Mixed.Inputs.Facts e ψ (cell B.T B.L0) (touch B ψ e) :=
  g.facts H ok off ap (h.unmarked H.physical iso off ap m)

theorem cap (H : Data B S w s P β γ A C Tbar)
    (m : Jump cal Λ ψ P.N) (g : Supply cal β γ A C ψ P.N n)
    (ok : ordinary ψ e) (iso : Isolated B e ε) (ap : cal.Applies e)
    (hv : ν ∈ Λ) (fine : ν < ψ/10^8) :
    Angles.cap e (cell B.T B.L0) ν := by
  by_cases b : marked B ψ e
  · exact h.marked_cap b ap m hv
  exact fun _ => (h.facts H m g ok b iso ap).cap.trans
    (Real.rpow_le_rpow_of_exponent_le m.one (by linarith [m.pos]))

end Before
end Passages.Marks
end
end CoulombR12
