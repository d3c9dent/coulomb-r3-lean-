import CoulombR12.Angular.Global

/-! The scalar acceleration and kinetic-energy derivatives in the radial example, with the enclosed mass of the actual solution. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ExampleDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open scoped RealInnerProductSpace Interval
variable {T S a b s t r c d ε δ R C p q M L : ℝ} {x v w y ξ η : R3} {z : PhasePoint}
  {P : Density T}
attribute [local irreducible] Density.move Density.J selfField
set_option synthInstance.maxSize 8192

open Angular (trajectory spin Flight)
open Radial (coeff mass)
open Isometries (Invariant)

def velocity (G : Flight T) (s : ℝ) := ‖G.X s‖⁻¹ * ⟪G.X s,G.V s⟫

lemma positive (G : Flight T) (j : 0 < spin (G.state 0)) (ht : t ∈ Icc 0 T) :
    0 < ‖G.X t‖ := by
  rw [← G.conserve ht,spin,Flight.state] at j
  by_contra! h
  have z := le_antisymm h (norm_nonneg _)
  simp only [z,zero_pow (by decide : 2 ≠ 0),zero_mul] at j
  linarith [sq_nonneg ⟪G.X t,G.V t⟫]

lemma accel (G : Flight T) (ht : t ∈ Ioo 0 T) (rp : 0 < ‖G.X t‖)
    (dv : HasDerivAt G.V (c • G.X t) t) :
    HasDerivAt (velocity G) (spin (G.state 0)/‖G.X t‖^3 + c * ‖G.X t‖) t := by
  have s := Radial.dnorm (G.dx t ht) rp
  have f := (G.dx t ht).inner ℝ dv
  refine ((s.inv rp.ne').mul f).congr_deriv ?_
  rw [← G.conserve (Ioo_subset_Icc_self ht),spin,Flight.state,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  simp only [Pi.inv_apply]
  field_simp
  ring

lemma vector (P : Density T) (h : Invariant (P.f 0)) (tn : 0 ≤ T) (z : PhasePoint)
    (ht : t ∈ Ioo 0 T) :
    let G := trajectory P h tn z
    HasDerivAt G.V (coeff P t ‖G.X t‖ • G.X t) t := by
  let G := trajectory P h tn z
  have m := Ioo_subset_Icc_self ht
  have v : HasDerivAt G.V (selfField P.f t (G.X t)) t :=
    ((Shooting.move_deriv P (left_mem_Icc.mpr tn) m z).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).snd
  exact v.congr_deriv (Radial.profile (Isometries.invariant P h m) (G.X t))

/-- The two displayed radial laws in the proof of the example.
The strict sign uses only nonzero angular momentum. -/
theorem radial (P : Density T) (h : Invariant (P.f 0)) (tn : 0 ≤ T) (z : PhasePoint)
    (ht : t ∈ Ioo 0 T) :
    let G := trajectory P h tn z
    let r := ‖G.X t‖
    let j₂ := spin (G.state 0)
    0 < j₂ →
      HasDerivAt (fun s => ‖G.X s‖) (velocity G t) t ∧
      HasDerivAt (velocity G) (j₂/r^3 + mass P t r / r^2) t ∧
      0 < j₂/r^3 + mass P t r / r^2 ∧
      HasDerivAt (fun s => ‖G.V s‖^2/2) ((mass P t r/r^2)*velocity G t) t := by
  intro G r j₂ j
  have rp : 0 < r := positive G j (Ioo_subset_Icc_self ht)
  have m := Ioo_subset_Icc_self ht
  have mp := (Radial.unit m (Isometries.invariant P h m) rp.le).1
  have dv : HasDerivAt G.V (coeff P t r • G.X t) t := vector P h tn z ht
  refine ⟨Radial.dnorm (G.dx t ht) rp,(accel G ht rp dv).congr_deriv ?_,by positivity,
    (dv.norm_sq.div_const 2).congr_deriv ?_⟩
  · change j₂/r^3 + coeff P t r*r = _
    rw [Radial.coefficient]
    field_simp
  rw [real_inner_smul_right,real_inner_comm,Radial.coefficient,velocity]
  unfold r at *
  field_simp

end
end CoulombR12.ExampleDetails
