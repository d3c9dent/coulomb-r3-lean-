import CoulombR12.Route.Fork
import CoulombR12.Route.Signed

/-! Combine the two negative-date exclusions with the positive-date estimate. Parent bounds need only hold for one admitting completion of each fiber. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Route
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {i j v w x y z o : V}
    {a T D R s t u r δ η : ℝ} {p q : V → RoughPin} {E : Set (V → RoughPin)}
    {e : RoughPin × RoughPin}
variable {M c A : ℝ≥0∞} {ν : V → Measure RoughPin} [∀ x, IsFiniteMeasure (ν x)]
    {m n : Measure R3} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {g : (V → RoughPin) → RoughVertexForces V (-a) T}
    {free : V → Prop} [DecidablePred free] {k : ℕ}

variable {B : RoughSpatialField} {N L K r₀ : ℝ}

open Returns
variable {P : Density T} {C : ℝ} {U : Set (RoughPin × RoughPin)}

def FreeCost (P : Density T) (D R C : ℝ) :=
  ∀ ⦃X Y⦄, Fork.Parent T D X → Fork.Parent T D Y → ∀ m n : Measure R3,
    IsProbabilityMeasure m → IsProbabilityMeasure n → ∀ p : ℝ,
    0 < p → p ≤ 1 → p ≤ T → ∀ B, MeasurableSet B → B ⊆ Fork.visits P X Y R p →
    ((Fork.ref T R m).prod (Fork.ref T R n)) B ≤ ENNReal.ofReal (C*p^(0.01:ℝ))

namespace Frame
variable (d : Frame V a T)

structure Input (P : Density T) (v w i j : V) (p : V → RoughPin) (e : RoughPin × RoughPin)
    (R D η : ℝ) : Prop where
  first : valid a T R e.1
  second : valid a T R e.2
  early₁ : Permit (η^(0.01:ℝ)) e.1
  early₂ : Permit (η^(0.01:ℝ)) e.2
  force₁ : d.g.force i = 0
  force₂ : d.g.force j = 0
  budget₁ : P.M*T+(d.impulse v).cost ≤ D
  budget₂ : P.M*T+(d.impulse w).cost ≤ D
  bound₁ : d.Bound (replace i j p e) v D
  bound₂ : d.Bound (replace i j p e) w D
  hit : d.Meet (replace i j p e) i j D η

theorem two_pins (f : d.B = Window.canonical P) (j₀ : 0 < R)
    (b : d.Split v w i j) (p : V → RoughPin) (ep : 0 < η) (eu : η ≤ 1) (et : η ≤ T)
    (cp : 0 < C) (c : FreeCost P D R C) (u : MeasurableSet U)
    (a₀ : ∀ e ∈ U, d.Input P v w i j p e R D η) :
    ((FreePin.ref a T R m).prod (FreePin.ref a T R n)) U ≤
      ENNReal.ofReal ((removed a T R+C)*η^(0.01:ℝ)) := by
  rcases U.eq_empty_or_nonempty with h|⟨e,h⟩
  · rw [h,measure_empty]; exact bot_le
  have j₁ := d.reg.origin.1.trans d.reg.origin.2
  have l := a₀ e h
  obtain ⟨x₀,y₀⟩ := d.parents b p e
  have hv := l.bound₁
  have hw := l.bound₂
  unfold Bound at hv hw
  rw [x₀] at hv
  rw [y₀] at hw
  obtain ⟨rp,ru,_⟩ := Fork.root ep eu
  have nn := removed_nn j₁ R
  rw [add_mul,ENNReal.ofReal_add (mul_nonneg nn rp.le) (mul_nonneg cp.le rp.le)]
  refine (remove j₁ j₀ rp ru (fun z hz =>
    ⟨(a₀ z hz).first.1.2,(a₀ z hz).second.1.2,(a₀ z hz).early₁,(a₀ z hz).early₂⟩)).trans
    (add_le_add le_rfl (c (d.parent f (p:=p) (x:=v) hv l.budget₁)
      (d.parent f (p:=p) (x:=w) hw l.budget₂) m n inferInstance inferInstance
      η ep eu et (U ∩ live T) (u.inter (live_meas T)) ?_))
  intro z hz
  have l₁ := a₀ z hz.1
  exact d.visits f b l₁.force₁ l₁.force₂ hz.2.1.1 hz.2.2.1 l₁.first.2 l₁.second.2 l₁.hit

end Frame

end
end CoulombR12.Route
