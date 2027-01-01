import CoulombR12.Primitive.Increment
import CoulombR3.Section3.KickStability

/-! Gronwall transfer in either direction without a global smallness assumption on the field. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Primitive
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Probe Exceptional
open CoulombR3.Section2.Background
attribute [local irreducible] Density.move Force.go
variable {n m : ℕ} {a T D R C L N c s t u r d ℓ κ K α β γ : ℝ} {P : Density T}
    {F : FlowData a T} {W : Weights} {G : Gate P}

open Passages Monitor Sync
open CoulombR3.Section2.Particles CoulombR3.Section3 CoulombR3.Section3.Orbit
open CoulombR3.Section4.Marginal (Free)
variable {S : Threshold W (Initial.law F.extended)}
  {k₀ : ℕ} {B : GroupSystem n} {H : SimpleGraph (Fin n)}
  {u₀ : Graph.Settings} {r₁ : Coordinates.Range} {Z D₀ : ℝ}
  {hn : 3 ≤ n} {hc : B.cls = fun _ => 0} {x : Free n} {Λ : Finset ℝ}

open Passages.Angles Route
variable {A : Calibration F.base} {e : LocalEdge B} {i j : Fin n}
  {V : Type u} [Fintype V] [DecidableEq V] {v y z o : V}
  {p : V → RoughPin} {b : Frame V a T} {U : Frame.Pulses b C n} {σ : V → Fin n}

variable {M r₀ : ℝ} {E : Set (V → RoughPin)}
    {ν : V → Measure RoughPin} [∀ i, IsFiniteMeasure (ν i)]
    {μ : V → Measure R3} [∀ i, IsProbabilityMeasure (μ i)]
open Comparison
open CoulombR3.Section3.TreeVolume
variable {J : SimpleGraph V} {q : Sym2 V} {f : RoughPin} {V₀ : Set PhasePoint}
    {r₂ : ℕ} {v₀ : PhasePoint}
variable {w₀ : Targets} (h : Stopped F r₁ u₀ D₀ Z Λ w₀ hn hc x)
    (facts : Facts A r₁ u₀ B) (strong : strongPin B T u₀ e)
open Rays
variable {ρ τ : ℝ}
variable {l : Level} {g : ℝ → R3}
variable (Y : RoughLeg (Icc (-a) T) F.base.E g)
  (acc : Accurate l F r₁ u₀ B) (sig : Signal l B a T C u₀ i g)

lemma delta_nn : 0 ≤ delta (F:=F) B i Y s := by unfold delta; positivity

include h acc sig in
theorem advance (hs : s ∈ Icc 0 B.t₁) (ht : t ∈ Icc 0 B.t₁) :
    delta (F:=F) B i Y t ≤ Real.exp ((1+F.C) * |t-s|) *
      (delta (F:=F) B i Y s + 2*cost l r₁ n) := by
  have sub := span h
  have c := h.orbit.physical
  have vx : ContinuousOn (B.v i) (Icc 0 B.t₁) := by rw [←c.zero]; exact B.hv_cont _
  have vy := Y.continuous_v.mono sub
  have ec : ContinuousOn (delta (F:=F) B i Y) (Icc 0 B.t₁) :=
    ((Restoration.one_x c i).sub (Y.continuous_x.mono sub)).norm.add (vx.sub vy).norm
  rw [mul_comm]
  refine rough_gronwall_unordered hs (show 0 ≤ 1+F.C from add_nonneg zero_le_one F.pos)
    (add_nonneg (delta_nn Y (B:=B) (i:=i) (s:=s)) (by positivity [@cost_nn n l r₁])) ec ?_ _ ht
  intro t ht'
  have arc := (uIoc_subset_uIcc (a:=s) (b:=t)).trans (uIcc_subset_Icc hs ht')
  have g : IntervalIntegrable (gap F B i Y) volume s t :=
    ((field_cont h i).mono (uIcc_subset_Icc hs ht')).intervalIntegrable.sub
      (Y.field_integrable _ (sub hs) _ (sub ht'))
  have j := intervalIntegrable_iff.mp g.norm
  have k := ((vx.sub vy).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := (ec.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  simp only [Pi.sub_apply] at k
  have b : (∫ r in Set.uIoc s t, ‖B.v i r - Y.v r‖) + (∫ r in Set.uIoc s t, ‖gap F B i Y r‖) ≤
      ∫ r in Set.uIoc s t, (1+F.C) * delta (F:=F) B i Y r := by
    rw [←integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r hr
    have z := arc hr
    have l : ‖gap F B i Y r‖ ≤ F.C*‖B.x i r-Y.x r‖ := by
      exact F.base.hE_lip_global _ _ _
    simp only [Pi.add_apply,delta]
    linarith only [l,norm_nonneg (B.x i r-Y.x r),mul_nonneg F.pos (norm_nonneg (B.v i r-Y.v r))]
  have d := Kick.diff_increment vx vy hs ht'
    (B.hx_int i s (c.zero.symm ▸ hs) t (c.zero.symm ▸ ht'))
    (Y.x_equation _ (sub hs) _ (sub ht'))
  have e := residual h Y acc sig hs ht'
  have r := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold delta at *
  linarith only [d,r,b,norm_le_norm_sub_add (B.v i t-Y.v t) (B.v i s-Y.v s)]

end
end CoulombR12.Primitive
