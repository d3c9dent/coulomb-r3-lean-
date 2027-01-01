import CoulombR12.MarkPins.Launch
import CoulombR3.Section3.VolumeLawControl

/-! The negative shear window and positive integrated test for a separate mark. -/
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

def projection (y : RoughPin) : Launch := (y.1,y.2.2)

lemma project (e : Control A T C M D μ) (cp : 0 < C) {S : Set Launch} (h : MapsTo projection U S) :
    μ U ≤ ENNReal.ofReal D * (volume.prod (roughPinVelocityLaw C)) S := by
  obtain ⟨m,hm,u⟩ := e.dom
  let _ : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  have v : MeasurePreserving projection (volume.prod (m.prod (roughPinVelocityLaw C)))
      (volume.prod (roughPinVelocityLaw C)) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod measurePreserving_snd
  refine (u U).trans ?_
  rw [smul_apply,smul_eq_mul]
  apply mul_le_mul_right
  have a : FreePin.ref A T C m ≤ volume.prod (m.prod (roughPinVelocityLaw C)) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  exact (a U).trans ((measure_mono (show U ⊆ projection ⁻¹' S from h)).trans
    (v.measure_preimage_le S))

def disk (c q : ℝ) := ENNReal.ofReal c * ENNReal.ofReal (257 * unitBallVolumeR3 * q^2)

lemma rect (e : Control A T C M D μ) (cp : 0 < C) (rp : 0 < R)
    (h : ∀ y ∈ U, y.1 ∈ Icc s t ∧ ‖y.2.2‖ ≤ R) :
    μ U ≤ ENNReal.ofReal D * disk (t-s) R := by
  have a : MapsTo projection U (Icc s t ×ˢ closedBall 0 R) :=
    fun y g => ⟨(h y g).1,mem_closedBall_zero_iff.mpr (h y g).2⟩
  let _ : IsFiniteMeasure (roughPinVelocityLaw C) :=
    ⟨(roughPinVelocityLaw_total cp).trans_lt ENNReal.ofReal_lt_top⟩
  apply (project e cp a).trans
  rw [Measure.prod_prod,Real.volume_Icc]
  exact mul_le_mul_right (mul_le_mul_right (roughPinVelocityLaw_ball C 0 rp) _) _

def central (F : FlowData a T) (J : Set PhasePoint) (P R b : ℝ) (z : PhasePoint) :=
  {y : RoughPin | y.1 ∈ Icc (-b) 0 ∧ ‖y.2.2‖ ≤ R ∨ y.1 ∈ Icc 0 T ∧
    ‖y.2.1‖ ≤ 2*widen F P ∧ signal F J P (child F y.1 z y.2) z}

def timePrice (T D R b r : ℝ) (n : ℕ) :=
  ENNReal.ofReal D * (disk b R + disk T r +
    ENNReal.ofReal r⁻¹ * ENNReal.ofReal (LaunchTest.tolerance n))

theorem estimate (e : Control A T C M d μ) (cp : 0 < C) (rp : 0 < R) (j : 0 < r)
    (pp : 0 < P) (h : J ⊆ K) (pr : Parent F K K' L D k n z)
    (g : reserve F P ≤ probe n) (b : ℝ) :
    μ (central F J P R b z) ≤ timePrice T d R b r n := by
  let V := {y : RoughPin | y.1 ∈ Icc (-b) 0 ∧ ‖y.2.2‖ ≤ R}
  have a := rect (U:=V) (s:=-b) (t:=0) e cp rp (fun _ i => i)
  rw [zero_sub,neg_neg] at a
  have s : central F J P R b z ⊆ V ∪ projection ⁻¹' accepted F K' n z := by
    rintro y (i|⟨u,l,o⟩)
    · exact Or.inl i
    exact Or.inr (positive u pp h pr g l o)
  have l := accepts pr cp j
  rw [Real.volume_Icc,sub_zero] at l
  have q := project (U:=projection ⁻¹' accepted F K' n z) (S:=accepted F K' n z)
    e cp (fun _ i => i)
  refine (measure_mono s).trans ((measure_union_le ..).trans ?_)
  rw [timePrice,add_assoc,mul_add (ENNReal.ofReal d) (disk b R)]
  exact add_le_add a (q.trans (mul_le_mul_right l _))

end
end CoulombR12.MarkPins
