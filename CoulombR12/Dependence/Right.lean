import CoulombR12.Dependence.Closed
import CoulombR12.Dependence.Envelope

/-! Strict improvement and propagation of both field estimates to the right. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Dependence
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move
set_option maxHeartbeats 800000
open CoulombR3.Section4.InitialWindow (rho)
open scoped ContDiff
variable {D : C11.Datum} {Q : Density S} {y₀ w₀ : PhasePoint} {θ : ℝ → ℝ}
  {B K H U A : ℝ}
attribute [local irreducible] Density.J selfField
set_option synthInstance.maxSize 8192

lemma transfer {X : Type} [NormedAddCommGroup X] {u v x y : X}
    (a : ‖u-x‖ ≤ ε/4) (b : ‖v-y‖ ≤ ε/4) (e : ‖x-y‖ ≤ ε/2) :
    ‖u-v‖ ≤ ε := by
  have h := norm_sub_le_norm_sub_add_norm_sub u x v
  have j := norm_sub_le_norm_sub_add_norm_sub x y v
  rw [norm_sub_rev y v] at j
  linarith only [a,b,e,h,j]

lemma right (le : S ≤ T) (ht : t ∈ Ico 0 S) (m : Monotone θ) (p : 0 < θ t)
    (h : Close P Q t (θ t/2)) : {s | Close P Q s (θ s)} ∈ 𝓝[>] t := by
  have i : Icc 0 S ⊆ Icc 0 T := Icc_subset_Icc_right le
  have j := Ico_subset_Icc_self ht
  obtain ⟨a,b,u⟩ := uniform P (show 0 < θ t/4 by positivity)
  obtain ⟨r,d,v⟩ := uniform Q (show 0 < θ t/4 by positivity)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ht.2),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t b),
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t d)] with s hs e sa sr
  have k : t ≤ s := le_of_lt hs
  have z : s ∈ Icc 0 S := ⟨ht.1.trans k,e⟩
  obtain ⟨a₁,a₂⟩ := u t (i j) s (i z) (mem_ball.mp sa)
  obtain ⟨b₁,b₂⟩ := v t j s z (mem_ball.mp sr)
  exact (show Close P Q s (θ t) from
    ⟨fun x => transfer (b₁ x) (a₁ x) (h.value x),
      fun x => transfer (b₂ x) (a₂ x) (h.deriv x)⟩).mono (m k)

lemma improve (q : Prefix P Q (envelope P R δ) t)
    (g : Supported (Q.f 0) R) (h : Near (P.f 0) (Q.f 0) δ) :
    Close P Q t (envelope P R δ t/2) := by
  rw [← area]
  exact compare (q.inside (right_mem_Icc.mpr q.time.1)) q.time (le_max_left ..)
    (fun _ hs => q.support g hs) (q.first (envelope_cont P R δ) h)

end
end CoulombR12.Dependence
