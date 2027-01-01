import CoulombR12.Launch.Velocity
import CoulombR12.WindowPayment.Margins

/-! The exact two-term cost of a velocity translated by a measurable function of launch time. The witness and its prefix may change with the launch. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.TerminalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Returns Exceptional Asymptotics
open CoulombR12.Tree (μ₁)
open Initial (ud regularity)
open FirstEquality (power power_le power_plus)
open LaunchPrice (cut scale)
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R
  Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Sync.size Scales.levels
variable {n J₀ : ℕ} {T C L D c p r q d x y v Q ψ τ ε b a δ G M N : ℝ}
    {K K' : Set PhasePoint} {X Y Z : Curve} {P : Density T}
    {w : Coordinates.Range}

open LaunchTest

def density (T : ℝ) :=
  volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3)

def price (T : ℝ) (n : ℕ) :=
  density T * power n (-2*ud) + power n (ud-regularity)

lemma exact_price (np : 0 < (n:ℝ)) (T : ℝ) :
    volume (Icc 0 T) * ENNReal.ofReal (257 * unitBallVolumeR3 * (cut n)^2) +
      ENNReal.ofReal (cut n)⁻¹ * ENNReal.ofReal ((n:ℝ)^(-regularity)) = price T n := by
  unfold price density cut
  rw [←Real.rpow_mul_natCast np.le,show -ud * ((2:ℕ):ℝ) = -2*ud by push_cast; ring,
    Real.rpow_neg np.le ud,inv_inv,
    ENNReal.ofReal_mul (by positivity [unitBallVolumeR3_nonneg] : 0 ≤ 257 * unitBallVolumeR3),
    ←mul_assoc,sub_eq_add_neg,power_plus np]
  rfl

theorem velocity (np : 0 < (n:ℝ)) (tn : 0 ≤ T) (dn : 0 ≤ D) (cp : 0 < C)
    (pn : 0 ≤ p) (rn : 0 ≤ r) (kk : LaunchTest.Range K L)
    (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q)
    (z : Z ∈ good P D p n) (X : Curve) {f : ℝ → R3} (m : Measurable f)
    {E : Set Launch} (h : ∀ e ∈ E, ∃ Y : Curve, ∃ s ∈ Icc 0 T,
      translate f e ∈ event P K d p s X Z ∧ (∀ a ∈ Icc 0 s, dist (X a) (Y a) ≤ r) ∧
      test P K' L d D n q Y s ≤ (n:ℝ)^(-regularity)) :
    (volume.prod (roughPinVelocityLaw C)) E ≤ price T n := by
  have g := last_spec (P:=P) (K:=K) (L:=L) (d:=d) (D:=D) (n:=n) (p:=p) (X:=X)
    tn (Real.rpow_nonneg np.le (-regularity))
  rw [←exact_price np]
  refine pin_cost kk cp (by unfold cut; positivity) z g.2 m ?_
  intro e t
  obtain ⟨Y,s,hs,u,v,w⟩ := h e t
  have a : s ∈ passing P K L d D n p X ((n:ℝ)^(-regularity)) :=
    ⟨hs,(test_transfer v k b dn rn pn).trans w⟩
  exact ⟨u.1,u.2.1.trans (le_last a),u.2.2⟩

end
end CoulombR12.TerminalDetails
