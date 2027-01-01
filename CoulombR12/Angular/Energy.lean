import CoulombR12.Angular.Flight

/-! The incoming speed and the outgoing modified energy cannot increase. -/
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

namespace Flight
variable (F : Flight T)

lemma away (k : 1 ≤ spin (F.state 0)) (ht : t ∈ Icc 0 T) :
    1 ≤ ‖F.X t‖*‖F.V t‖ := by
  rw [← F.conserve ht] at k
  change 1 ≤ ‖F.X t‖^2*‖F.V t‖^2 - ⟪F.X t,F.V t⟫^2 at k
  rw [← mul_pow] at k
  nlinarith [sq_nonneg ⟪F.X t,F.V t⟫,mul_nonneg (norm_nonneg (F.X t)) (norm_nonneg (F.V t))]

lemma radius (k : 1 ≤ spin (F.state 0)) (ht : t ∈ Icc 0 T) :
    0 < ‖F.X t‖ := by
  have e := F.away k ht
  exact lt_of_le_of_ne (norm_nonneg _) fun n => by rw [← n,zero_mul] at e; linarith

def energy (t : ℝ) := ‖F.V t‖^2/2 + ‖F.X t‖⁻¹

lemma gain (k : 1 ≤ spin (F.state 0)) (ht : t ∈ Ioo 0 T) (h : 0 ≤ ⟪F.X t,F.V t⟫) :
    ∃ p, HasDerivAt F.energy p t ∧ p ≤ 0 := by
  obtain ⟨c,_,b,_,d⟩ := F.rate ht
  have u := F.radius k (Ioo_subset_Icc_self ht)
  have j := (Radial.dnorm (F.dx t ht) u).inv u.ne'
  refine ⟨_,(d.div_const 2).add j,?_⟩
  have e : c ≤ 1 / ‖F.X t‖^3 := (le_div_iff₀ (by positivity)).mpr b
  convert sub_nonpos.mpr (mul_le_mul_of_nonneg_right e h) using 1
  field_simp
  ring

lemma arith {u w y i j : ℝ} (a : w^2 ≤ y^2) (g : u^2/2+i ≤ w^2/2+j)
    (r : j ≤ w) (l : w ≤ y) (h : 0 ≤ i) (n : 0 ≤ y) : u ≤ y+1 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith

lemma outgoing (k : 1 ≤ spin (F.state 0)) (i : b ∈ Icc 0 t) (ht : t ∈ Icc 0 T)
    (right : ∀ s ∈ Ioo b t, 0 ≤ ⟪F.X s,F.V s⟫) : F.energy t ≤ F.energy b := by
  have e : ContinuousOn F.energy (Icc b t) := by
    unfold energy
    exact ((F.cv.norm.pow 2).div_const 2).continuousOn.add
      ((F.cx.norm.continuousOn (s:=Icc b t)).inv₀ (fun s hs =>
        (F.radius k (t:=s) ⟨i.1.trans hs.1,hs.2.trans ht.2⟩).ne'))
  exact decrease i.2 e (fun s hs => F.gain k (t:=s)
    ⟨i.1.trans_lt hs.1,hs.2.trans_le ht.2⟩ (right s hs))

lemma turn (ht : t ∈ Icc 0 T) :
    ∃ b ∈ Icc 0 t, (∀ s ∈ Ioo 0 b, ⟪F.X s,F.V s⟫ ≤ 0) ∧
      ∀ s ∈ Ioo b t, 0 ≤ ⟪F.X s,F.V s⟫ := by
  have h : Continuous (fun s => ⟪F.X s,F.V s⟫) := F.cx.inner (𝕜:=ℝ) F.cv
  apply Angular.split ht.1 h.continuousOn
  apply increase h.continuousOn
  intro s hs
  obtain ⟨c,n,_,d,_⟩ := F.rate (t:=s) ⟨hs.1,hs.2.trans_le ht.2⟩
  exact ⟨c * ‖F.X s‖^2 + ‖F.V s‖^2,d,add_nonneg (mul_nonneg n (sq_nonneg _)) (sq_nonneg _)⟩

lemma incoming (i : b ∈ Icc 0 T) (left : ∀ s ∈ Ioo 0 b, ⟪F.X s,F.V s⟫ ≤ 0) :
    ‖F.V b‖^2 ≤ ‖F.V 0‖^2 := by
  apply decrease (f:=fun s => ‖F.V s‖^2) i.1 (F.cv.norm.pow 2).continuousOn
  intro s hs
  obtain ⟨c,n,_,_,d⟩ := F.rate (t:=s) ⟨hs.1,hs.2.trans_le i.2⟩
  exact ⟨2*c*⟪F.X s,F.V s⟫,d,mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two n) (left s hs)⟩

theorem velocity (k : 1 ≤ spin (F.state 0)) (ht : t ∈ Icc 0 T) :
    ‖F.V t‖ ≤ ‖F.V 0‖ + 1 := by
  obtain ⟨b,i,left,right⟩ := F.turn ht
  have j : b ∈ Icc 0 T := ⟨i.1,i.2.trans ht.2⟩
  have a := F.incoming j left
  have g := F.outgoing k i ht right
  have r : ‖F.X b‖⁻¹ ≤ ‖F.V b‖ := (inv_le_iff_one_le_mul₀ (F.radius k j)).mpr
    ((F.away k j).trans_eq (mul_comm _ _))
  have l : ‖F.V b‖ ≤ ‖F.V 0‖ := le_of_sq_le_sq a (norm_nonneg _)
  unfold energy at g
  exact arith a g r l (inv_nonneg.mpr (norm_nonneg (F.X t))) (norm_nonneg (F.V 0))

end Flight

end
end CoulombR12.Angular
