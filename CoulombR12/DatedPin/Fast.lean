import CoulombR12.DatedPin.Witness

/-! The inverse speed from the projected law cancels the duration gain Q. -/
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

def expensive (F : FlowData a T) (C M : ℝ) :=
  16*growth F.toDensity * 2 * (2*growth F.toDensity*C) * (widen F (factor F C M))^2

theorem separate_fast (cp : 1 ≤ C) (qp : 0 < Q) (pp : 0 < p) (mp : 0 ≤ M)
    (e : Control A T Y H L ν) (yp : 0 < Y) [SFinite ν]
    (s : limit F C M*p < Q) (o : enlarged J (factor F C M*p) ⊆ K)
    (g : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖F.toDensity.move 0 t x‖ < R)
    (h : ∀ x ∈ U, Separate F J p Q C M A x.1 x.2)
    (b : volume (visit F.toDensity K R (Initial.lag F/2) (widen F (factor F C M*p))
      (2*growth F.toDensity*(C*Q))) ≤
      ENNReal.ofReal ((n:ℝ)^(η/2) * (2*growth F.toDensity*(C*Q)) * (widen F (factor F C M*p))^2)) :
    (volume.prod ν) U ≤ ENNReal.ofReal L *
      ENNReal.ofReal (expensive F C M * (n:ℝ)^(η/2) * p^2) := by
  let V := visit F.toDensity K R (Initial.lag F/2) (widen F (factor F C M*p))
    (2*growth F.toDensity*(C*Q))
  have l : MapsTo drop U (reflected F.toDensity ⁻¹' V) :=
    fun _ i => (h _ i).record cp mp qp pp s o g
  have r := cutoffV_pos F qp
  apply (weight e yp r l (fun _ i => ((h _ i).test s).1)).trans
  apply mul_le_mul_right
  apply (mul_le_mul_right ((reflection F.toDensity V).trans (mul_le_mul_right b _)) _).trans
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num),
    ←ENNReal.ofReal_mul (inv_pos.mpr r).le]
  apply le_of_eq
  congr 1
  have gp := growth_pos F.toDensity
  unfold expensive widen cutoffV
  field_simp

end
end CoulombR12.DatedPin
