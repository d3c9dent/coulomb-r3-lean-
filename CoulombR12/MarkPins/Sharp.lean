import CoulombR12.MarkPins.Separate

/-! Keep the full inverse speed gain once the central velocity has a lower bound. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.MarkPins
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open Returns Passages
open Initial (lag lag_pos ud Parent probe)
variable {n k : ℕ} {a T P Q p r R s t u d ψ L D C : ℝ} {F : FlowData a T}
    {J K K' E : Set PhasePoint} {x y z w : PhasePoint}
attribute [local irreducible] Density.move
open CoulombR3.Section3.TreeVolume (Control)
variable {μ : Measure RoughPin} {A M b : ℝ} {U : Set RoughPin}
lemma outside (cp : 0 < C) (rp : 0 < r) {E : Set Launch} (m : MeasurableSet E) :
    (volume.prod (roughPinVelocityLaw C)) (E \ (univ ×ˢ closedBall (0:R3) r)) ≤
      ENNReal.ofReal r⁻¹ * volume E := by
  let _ : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  rw [Measure.prod_apply (m.diff (MeasurableSet.univ.prod measurableSet_closedBall)),
    Measure.volume_eq_prod,Measure.prod_apply m,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  have e : Prod.mk t ⁻¹' (E \ (univ ×ˢ closedBall (0:R3) r)) =
      (Prod.mk t ⁻¹' E) \ closedBall (0:R3) r := by ext y; simp
  dsimp only
  rw [e]
  exact LaunchTest.velocity_outer _ rp (m.preimage (measurable_const.prodMk measurable_id))

def sharpPrice (D R b r : ℝ) (n : ℕ) :=
  ENNReal.ofReal D * (disk b R + ENNReal.ofReal r⁻¹ * ENNReal.ofReal (LaunchTest.tolerance n))

theorem sharp (e : Control A T C M d μ) (cp : 0 < C) (rp : 0 < R) (j : 0 < r)
    (pp : 0 < P) (h : J ⊆ K) (pr : Parent F K K' L D k n z)
    (g : reserve F P ≤ probe n) (b : ℝ) :
    μ {y ∈ central F J P R b z | 0 ≤ y.1 → r < ‖y.2.2‖} ≤ sharpPrice d R b r n := by
  let V := {y : RoughPin | y.1 ∈ Icc (-b) 0 ∧ ‖y.2.2‖ ≤ R}
  let S := accepted F K' n z \ (univ ×ˢ closedBall (0:R3) r)
  have a := rect (U:=V) (s:=-b) (t:=0) e cp rp (fun _ i => i)
  rw [zero_sub,neg_neg] at a
  have s : {y ∈ central F J P R b z | 0 ≤ y.1 → r < ‖y.2.2‖} ⊆ V ∪ projection ⁻¹' S := by
    rintro y ⟨i|⟨u,l,o⟩,f⟩
    · exact Or.inl i
    exact Or.inr ⟨positive u pp h pr g l o,fun g => (f u.1).not_ge (mem_closedBall_zero_iff.mp g.2)⟩
  have m : MeasurableSet (accepted F K' n z) :=
    (LaunchTest.event_meas _ pr.range.closed _ _ _ _ _).preimage
      (LaunchTest.translate_volume (meas_velocity F z)).measurable
  have q := project (U:=projection ⁻¹' S) (S:=S) e cp (fun _ i => i)
  refine (measure_mono s).trans ((measure_union_le ..).trans ?_)
  rw [sharpPrice,mul_add]
  exact add_le_add a (q.trans (mul_le_mul_right ((outside cp j m).trans
    (mul_le_mul_right (accepted_volume pr) _)) _))

end
end CoulombR12.MarkPins
