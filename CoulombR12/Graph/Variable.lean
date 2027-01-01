import CoulombR12.Graph.Weights

/-! Variation along a fixed physical system. -/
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

theorem continuous_w (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :
    Continuous (realMass B r e) :=
  (wt_cont H.h0 B.hT r.tp r.ap H.n₃ e).1

omit H in
theorem continuous_gain (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    ContinuousOn (gain B r e) (Icc 0 P.t₁) :=
  (factor_cont ..).comp_continuousOn (signal_cont hP e)

theorem continuous_raised (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    ContinuousOn (raised B r e) (Icc 0 P.t₁) :=
  (H.continuous_w B r e).continuousOn.sup (continuousOn_const.inf
    ((continuous_gain hP r e).mul (H.continuous_w B r e).continuousOn))

theorem continuous_total (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    ContinuousOn (total B r e) (Icc 0 P.t₁) := by
  unfold total
  by_cases tag : marked B r.ψ e
  · simp only [tag,ite_true]
    exact continuousOn_const
  · simp only [tag,ite_false]
    exact H.continuous_raised hP r e

theorem continuous_ratio (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    ContinuousOn (ratio B r e) (Icc 0 P.t₁) :=
  (H.continuous_raised hP r e).div (H.continuous_w B r e).continuousOn
    (fun _ ht => (H.prefix_pos B r e ht).ne')

theorem mono_w (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :
    Monotone (realMass B r e) := by
  let := (H.omega B r e).finite
  exact fun _ _ le => measureReal_mono (Iic_subset_Iic.mpr le)

theorem mono_gain (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    MonotoneOn (gain B r e) (Icc 0 P.t₁) :=
  fun _ a _ b ab => factor_mono (by linarith [H.n₃]) (H.pos e) (min_le_left ..)
    (mul_pos r.ep (H.pos e)) (signal_mono hP e a.1 ab b.2)

theorem mono_total (hP : IsPhysicalSystem B S w s P) (r : Settings) (e : LocalEdge P) :
    MonotoneOn (total B r e) (Icc 0 P.t₁) := by
  intro x hx y hy h
  unfold total
  split
  · exact le_rfl
  · have g := H.mono_w B r e h
    exact max_le_max g (min_le_min le_rfl (mul_le_mul
      (H.mono_gain hP r e hx hy h) g (H.prefix_pos B r e hx).le
        (zero_le_one.trans (H.gain_bounds B r e y).1)))

theorem start_gain (B : VlasovBackground) (r : Settings) (e : LocalEdge P) :
    gain B r e 0 = 1 := by
  have q := mul_pos r.ep (H.pos e)
  apply factor_one q
  simpa [signal,magnitude] using (half_pos q).le

theorem start_mass (off : ¬marked B r₀.ψ e) :
    total B r₀ e 0 = realMass B r₀ e 0 := by
  rw [total,ite_eq_right off,raised,H.start_gain,boost_one]

theorem full_gain (bad : ¬ Isolated B e r₀.ε) (slow : e.initialScale ≤ P.N^(-r₀.ζ/4)) :
    gain B r₀ e P.t₁ = ceiling P.N e.initialScale :=
  factor_full (mul_pos r₀.ep (H.pos e)) (not_le.mp bad).le slow

theorem fixed (off : ¬marked B r₀.ψ e) (big : P.N^(-(4*α)) ≤ total B r₀ e t)
    (room : 4*α < min r₀.κ (10*r₀.a)) : total B r₀ e t = realMass B r₀ e t := by
  rw [total,ite_eq_right off] at big ⊢
  exact no_cycle (by linarith [H.n₃]) (by
    unfold toll
    split
    · exact room.trans_le (min_le_left ..)
    · exact room.trans_le (min_le_right ..)) big

end Setup
end Passages.Graph
end
end CoulombR12
