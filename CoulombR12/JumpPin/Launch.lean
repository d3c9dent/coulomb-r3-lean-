import CoulombR12.DatedPin.Separate
import CoulombR12.Kernels.Single

/-! Integrated return for a close pair in time, parent, and relative velocity coordinates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
open CoulombR3.Section2.Background MarkPins
open DatedPin (Pin factor limit visit)
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}
    {a s t u C D M r A N q : ℝ} {F : FlowData a T} {z e x y : PhasePoint} {J : Set PhasePoint}
    {Y : Set Pin} {w : Pin}
attribute [local irreducible] Density.move

structure Launch (F : FlowData a T) (J : Set PhasePoint) (p Q C M A : ℝ)
    (w : Pin) : Prop where
  parent : w.1 ∈ enlarged J p
  time : w.2.1 ∈ Icc (-A) T
  early : -(M*p/Q) ≤ w.2.1
  speed : ‖w.2.2‖ ≤ C*Q
  test : limit F C M*p < Q →
    signal F J p (child F (max w.2.1 0) w.1 (0,w.2.2)) w.1

theorem Launch.record (h : Launch F J p Q C M A w)
    (cp : 1 ≤ C) (mp : 0 ≤ M) (qp : 0 < Q) (pp : 0 < p) (big : limit F C M*p < Q)
    (o : enlarged J (factor F C M*p) ⊆ K)
    (g : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖F.toDensity.move 0 t x‖ < R) :
    DatedPin.reflected F.toDensity w ∈ visit F.toDensity K R (Initial.lag F/2)
      (widen F (factor F C M*p)) (2*growth F.toDensity*(C*Q)) := by
  have u : max w.2.1 0 ∈ Icc (0:ℝ) T := ⟨le_max_right ..,max_le h.time.2 (Initial.ends F)⟩
  obtain ⟨hs,j⟩ := DatedPin.compare_time F mp qp pp big h.early h.time.2
  have k : ‖((0:R3),w.2.2)‖ ≤ C*Q := by simpa [Prod.norm_def] using h.speed
  have f := DatedPin.move_signal (h.test big) u hs (zero_lt_one.trans_le cp) mp qp pp k j
  exact DatedPin.admission hs h.speed f o g

def largeCost (F : FlowData a T) (C M : ℝ) :=
  2*(2*growth F.toDensity*C) * (widen F (factor F C M))^2

theorem fast (cp : 1 ≤ C) (qp : 0 < Q) (pp : 0 < p) (mp : 0 ≤ M)
    (s : limit F C M*p < Q) (o : enlarged J (factor F C M*p) ⊆ K)
    (g : ∀ t ∈ Icc 0 T, ∀ x ∈ K, ‖F.toDensity.move 0 t x‖ < R)
    (h : ∀ x ∈ Y, Launch F J p Q C M A x)
    (b : volume (visit F.toDensity K R (Initial.lag F/2) (widen F (factor F C M*p))
      (2*growth F.toDensity*(C*Q))) ≤
      ENNReal.ofReal ((n:ℝ)^(η/2) * (2*growth F.toDensity*(C*Q)) * (widen F (factor F C M*p))^2)) :
    volume Y ≤ ENNReal.ofReal (largeCost F C M * (n:ℝ)^(η/2) * Q * p^2) := by
  let V := visit F.toDensity K R (Initial.lag F/2) (widen F (factor F C M*p))
    (2*growth F.toDensity*(C*Q))
  have l : Y ⊆ DatedPin.reflected F.toDensity ⁻¹' V := fun _ i => (h _ i).record cp mp qp pp s o g
  apply ((measure_mono l).trans ((DatedPin.reflection F.toDensity V).trans
    (mul_le_mul_right b _))).trans_eq
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num)]
  unfold largeCost widen
  ring_nf

end
end CoulombR12.JumpPin
