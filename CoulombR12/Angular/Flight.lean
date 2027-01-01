import CoulombR12.Angular.Monotone

/-! Squared angular momentum is constant along every radial characteristic. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Angular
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
open Isometries (Invariant)
open Radial (coeff mass nonneg unit profile)
variable {I : Initial} {X V : ℝ → R3} {f g : ℝ → ℝ}
set_option synthInstance.maxSize 8192

/-- Squared angular momentum. -/
def spin (z : PhasePoint) := ‖z.1‖^2*‖z.2‖^2 - ⟪z.1,z.2⟫^2

structure Flight (T : ℝ) where
  X : ℝ → R3
  V : ℝ → R3
  cx : Continuous X
  cv : Continuous V
  dx : ∀ t ∈ Ioo 0 T, HasDerivAt X (V t) t
  dv : ∀ t ∈ Ioo 0 T, ∃ c : ℝ, HasDerivAt V (c • X t) t ∧ 0 ≤ c ∧ c * ‖X t‖^3 ≤ 1

def trajectory (P : Density T) (h : Invariant (P.f 0)) (tn : 0 ≤ T) (z : PhasePoint) :
    Flight T where
  X t := (P.move 0 t z).1
  V t := (P.move 0 t z).2
  cx := (P.curve_cont 0 z).fst
  cv := (P.curve_cont 0 z).snd
  dx t ht := ((Shooting.move_deriv P (left_mem_Icc.mpr tn) (Ioo_subset_Icc_self ht) z).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).fst
  dv t ht := by
    have m := Ioo_subset_Icc_self ht
    have g := Isometries.invariant P h m
    have d : HasDerivAt (fun r => (P.move 0 r z).2) (selfField P.f t (P.move 0 t z).1) t :=
      ((Shooting.move_deriv P (left_mem_Icc.mpr tn) m z).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).snd
    let x := (P.move 0 t z).1
    refine ⟨coeff P t ‖x‖,d.congr_deriv (profile g x),nonneg m g (norm_nonneg x),?_⟩
    change coeff P t ‖x‖ * ‖x‖^3 ≤ 1
    by_cases a : ‖x‖ = 0
    · simp [a]
    rw [Radial.coefficient,div_mul_cancel₀ _ (pow_ne_zero _ a)]
    exact (unit m g (norm_nonneg x)).2

namespace Flight
variable (F : Flight T)

def state (t : ℝ) : PhasePoint := (F.X t,F.V t)

lemma rate (ht : t ∈ Ioo 0 T) :
    ∃ c : ℝ, 0 ≤ c ∧ c * ‖F.X t‖^3 ≤ 1 ∧
      HasDerivAt (fun s => ⟪F.X s,F.V s⟫) (c * ‖F.X t‖^2 + ‖F.V t‖^2) t ∧
      HasDerivAt (fun s => ‖F.V s‖^2) (2 * c * ⟪F.X t,F.V t⟫) t := by
  obtain ⟨c,d,n,b⟩ := F.dv t ht
  refine ⟨c,n,b,((F.dx t ht).inner ℝ d).congr_deriv ?_,d.norm_sq.congr_deriv ?_⟩
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [real_inner_smul_right,real_inner_comm,mul_assoc]

theorem conserve (ht : t ∈ Icc 0 T) : spin (F.state t) = spin (F.state 0) := by
  have u : Continuous (fun s => spin (F.state s)) :=
    ((F.cx.norm.pow 2).mul (F.cv.norm.pow 2)).sub ((F.cx.inner (𝕜:=ℝ) F.cv).pow 2)
  apply preserve ht.1 u.continuousOn
  intro s hs
  have j : s ∈ Ioo 0 T := ⟨hs.1,hs.2.trans_le ht.2⟩
  obtain ⟨c,_,_,d,e⟩ := F.rate j
  refine ((((F.dx s j).norm_sq).mul e).sub (d.pow 2)).congr_deriv ?_
  ring

end Flight

end
end CoulombR12.Angular
