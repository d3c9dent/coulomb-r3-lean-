import CoulombR12.ConjugateDetails.Phase

/-! Literal conjugation by a signed two-time flow. Its derivative differs from the identity by O(d(p+dq)), uniformly in the input phase and throughout the translation box. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ConjugateDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleVisit (coast gain gp travel_bound)
open ShortBranch (change place pin)
open ShortFlow (Step rate rate_nn)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t p q C L D : ℝ} {F : FlowData a T} {x y z w : PhasePoint}

def shift (F : FlowData a T) (s t : ℝ) (z : PhasePoint) :=
  between F t s ∘ (fun u => u + z) ∘ between F s t

theorem regular (F : FlowData a T) (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (z : PhasePoint) :
    Differentiable ℝ (shift F s t z) ∧ MeasurePreserving (shift F s t z) volume volume :=
  ⟨(maps F ht hs).1.comp ((differentiable_id.add_const z).comp (maps F hs ht).1),
    (maps F ht hs).2.comp (((measurePreserving_add_right volume z.1).prod (measurePreserving_add_right volume z.2)).comp (maps F hs ht).2)⟩

theorem position (F : FlowData a T) (s t : ℝ) (x z : PhasePoint) :
    shift F s t z (coast F t x) = coast F t (place F s x z) := by
  have eq : (change F t).symm (coast F t x) = x := (change F t).symm_apply_apply x
  simp only [shift,between,comp_apply,eq,place]

theorem displacement (h : Step F C p q s t L) (small : (1+F.M)*|t-s| ≤ 1/2)
    (m : z ∈ box (C*p) (C*q)) (x y : PhasePoint) :
    ‖(shift F s t z x-x)-(shift F s t z y-y)‖ ≤
      rate F C * |t-s| * L * ‖x-y‖ := by
  obtain ⟨u,rfl⟩ := (show Surjective (coast F t) from (change F t).surjective) x
  obtain ⟨v,rfl⟩ := (show Surjective (coast F t) from (change F t).surjective) y
  rw [position,position,sub_sub_sub_comm]
  exact h.conjugate small (by rw [pin,add_sub_cancel_left];exact m)
    (by rw [pin,pin,add_sub_cancel_left,add_sub_cancel_left])

theorem derivative (h : Step F C p q s t L) (small : (1+F.M)*|t-s| ≤ 1/2)
    (m : z ∈ box (C*p) (C*q)) (x : PhasePoint) :
    ‖fderiv ℝ (shift F s t z) x - ContinuousLinearMap.id ℝ PhasePoint‖ ≤
      rate F C * |t-s| * L := by
  have nn := mul_nonneg (mul_nonneg (rate_nn F h.cp) (abs_nonneg (t-s)))
    (h.pp.le.trans h.space)
  have l : LipschitzWith ⟨_,nn⟩ (fun y => shift F s t z y - y) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [dist_eq_norm,dist_eq_norm];exact displacement h small m u v
  have d := (regular F h.hs h.ht z).1 x
  rw [←(d.hasFDerivAt.sub (hasFDerivAt_id (𝕜:=ℝ) x)).fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (x₀:=x) l

theorem conjugate (h : Step F C p q s t L) (small : (1+F.M)*|t-s| ≤ 1/2)
    (short : |t-s| ≤ D) (m : z ∈ box (C*p) (C*q)) (x : PhasePoint) :
    ‖fderiv ℝ (shift F s t z) x - ContinuousLinearMap.id ℝ PhasePoint‖ ≤
      rate F C * |t-s| * (p + |t-s| * q) ∧
    rate F C * |t-s| * (p + |t-s| * q) ≤ 2*rate F C * D * L := by
  have h' : Step F C p q s t (p + |t-s| * q) :=
    ⟨h.toSizes,h.hs,h.ht,le_add_of_nonneg_right (by positivity [h.qp]),
      le_add_of_nonneg_left h.pp.le⟩
  refine ⟨derivative h' small m x,?_⟩
  rw [show 2*rate F C*D*L = rate F C*D*(L+L) by ring]
  have a := rate_nn F h.cp
  have b := (abs_nonneg _).trans short
  exact mul_le_mul (mul_le_mul_of_nonneg_left short a) (add_le_add h.space h.delay)
    (h.pp.trans_le h'.space).le (by positivity)

end
end CoulombR12.ConjugateDetails
