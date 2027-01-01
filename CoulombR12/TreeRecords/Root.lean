import CoulombR12.TreeRecords.Choices

/-! Polynomial cost of the initial record, uniform in the root scale a and perturbation size b above N⁻¹. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.TreeRecords
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m j K : ℕ} {P : GroupSystem k} {X Y : TestGroup k}
    {s t a b c d C D Q L β δ : ℝ}
open PolyDetails
variable {i : Fin k} {g : ℝ}
open LeafDetails
variable {B : VlasovBackground} {N : ℝ} {f : Fin k → ℕ}
variable {α : Type u} {U : Type} {V : Type} {P₀ P₁ : α → Prop} {r : α → U} {w : α → V}

def initial (k : ℕ) (A N : ℝ) :=
  (2*(A+1)+3)^(6*k)*N^(9*k)

theorem capacity {A : ℝ} (cp : 0 ≤ A) (np : 1 ≤ N) :
    count k (A*N^2) ((A+1)*N) ≤ initial k A N := by
  have pos := zero_le_one.trans np
  have z : 1 ≤ N^2 := one_le_pow₀ np
  have x : 2*(A*N^2)+3 ≤ (2*(A+1)+3)*N^2 := by linarith
  have y : 2*((A+1)*N)+3 ≤ (2*(A+1)+3)*N := by linarith
  calc
    _ ≤ ((2*(A+1)+3)*N^2)^(3*k)*((2*(A+1)+3)*N)^(3*k) := by unfold count; gcongr
    _ = _ := by
      unfold initial
      rw [mul_pow,mul_pow,←pow_mul, mul_mul_mul_comm,←pow_add,←pow_add]
      rw [show 3*k+3*k = 6*k by omega,show 2*(3*k)+3*k = 9*k by omega]

theorem root_cells {M : TestGroup k → Prop} (na : N⁻¹ ≤ a)
    (nb : N⁻¹ ≤ b) (np : 1 ≤ N)
    (all : ∀ X, M X → IsNetGroup B.E B.L0 B.C0 B.Emax b N s f X) :
    Fits M (fun X => record X a b 0) (initial k B.C0 N) := by
  have pn := zero_lt_one.trans_le np
  have ap := (inv_pos.mpr pn).trans_le na
  have bp := (inv_pos.mpr pn).trans_le nb
  have h : 0 ≤ B.C0 := zero_le_one.trans B.hC0
  have A : 1 ≤ N*a := by simpa only [mul_inv_cancel₀ pn.ne'] using mul_le_mul_of_nonneg_left na pn.le
  have D : 1 ≤ N*b := by simpa only [mul_inv_cancel₀ pn.ne'] using mul_le_mul_of_nonneg_left nb pn.le
  refine Fits.le (boxes M 0 (fun _ => 0) (fun _ => 0) ap bp (by positivity)
    (by positivity) ?_) (capacity h np)
  intro X m i
  obtain ⟨_,_,_,c,_,_,_,_,g⟩ := all X m
  have e := X.hinit_xv i
  rw [c] at e
  have z : (0:ℝ) ∈ X.J := ⟨X.ht₀.le,horizon X⟩
  simp only [sub_zero]
  constructor
  · calc
      _ ≤ B.C0 := (le_add_of_nonneg_right (norm_nonneg _)).trans e
      _ ≤ B.C0*(N*a)*(N*b) := (le_mul_of_one_le_right h A).trans
        (le_mul_of_one_le_right (by positivity) D)
      _ = _ := by ring
  · rw [show X.u i 0 = X.v i 0-X.g i 0 by rw [X.hv_eq i 0 z,add_sub_cancel_right] ]
    refine (norm_sub_le _ _).trans ?_
    have l := le_mul_of_one_le_right h D
    have u := le_mul_of_one_le_left bp.le np
    linarith [g i 0 z,norm_nonneg (X.x i 0)]

end
end CoulombR12.TreeRecords
