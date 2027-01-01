import CoulombR12.DatedPin.Witness

/-! The slow separate pin uses only its time range and velocity disk. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

open CoulombR3.Section2.Background MarkPins
variable {a s t u C D M r : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
attribute [local irreducible] Density.move
open CoulombR3.Section3.TreeVolume (Control)
variable {ν : Measure RoughPin} {A L Y H : ℝ} {U : Set (PhasePoint × RoughPin)}

def cheap (T A D C L : ℝ) :=
  volume.real (closedBall (0:PhasePoint) D) * ((T+A) * (257*unitBallVolumeR3*(C*L)^2))

theorem separate_slow (cp : 1 ≤ C) (qp : 0 < Q) (ap : 0 ≤ A)
    (e : Control A T Y H L ν) (yp : 0 < Y) [SFinite ν]
    (s : Q ≤ limit F C M*p) (o : enlarged J p ⊆ closedBall 0 D)
    (h : ∀ x ∈ U, Separate F J p Q C M A x.1 x.2) :
    (volume.prod ν) U ≤ ENNReal.ofReal L * ENNReal.ofReal (cheap T A D C (limit F C M)*p^2) := by
  let V := closedBall (0:PhasePoint) D
  let E := {x : RoughPin | x.1 ∈ Icc (-A) T ∧ ‖x.2.2‖ ≤ C*Q}
  have sub : U ⊆ V ×ˢ E :=
    fun x i => ⟨o (h x i).parent,(h x i).time,(h x i).speed⟩
  have cl := zero_lt_one.trans_le cp
  have b := rect (U:=E) (s:=-A) (t:=T) e yp (mul_pos cl qp) (fun _ i => i)
  apply (measure_mono sub).trans
  rw [Measure.prod_prod]
  apply (mul_le_mul_right b _).trans
  have k : volume V = ENNReal.ofReal (volume.real V) :=
    (ENNReal.ofReal_toReal measure_closedBall_lt_top.ne).symm
  have t := add_nonneg (Initial.ends F) ap
  rw [k,mul_left_comm,disk,sub_neg_eq_add,←ENNReal.ofReal_mul t,
    ←ENNReal.ofReal_mul measureReal_nonneg]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ volume.real V * ((T+A) * (257*unitBallVolumeR3*(C*(limit F C M*p))^2)) := by
      have := unitBallVolumeR3_nonneg
      gcongr
    _ = _ := by unfold V cheap; ring

end
end CoulombR12.DatedPin
