import CoulombR12.Returns.TwoFree

/-! The relative-phase restriction need be known at just one time. It implies
a speed bound on the whole physical interval, even with an extra force. -/

open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Returns
variable {T R s t u a d p q r A c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}
namespace Chart
open CoulombR12.Units (domain domain_meas tests_domain)
variable {B D : ℝ} {n : ℕ}
attribute [local irreducible] Force.go

variable {Q : ℝ} {H : Force T}

def visitsTwo (P : Density T) (H : Force T) (K : Set PhasePoint) (d p q Q : ℝ) :=
  {z : Twin | z.1 ∈ K ∧ z.2 ∈ K ∧
    (∃ u ∈ Icc 0 T, dist (H.go P 0 u z.1) (P.move 0 u z.2) ≤ Q) ∧
    ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, d ≤ |t-s| ∧ gap P H 0 z s ≤ p ∧ gap P H 0 z t ≤ q}

theorem reference_range (P : Density T) (D : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T, ∀ z : PhasePoint, ‖z‖ ≤ D → ‖P.move 0 t z‖ < R := by
  obtain ⟨C,h⟩ := (show IsCompact (Icc (0:ℝ) T) from isCompact_Icc).exists_bound_of_continuousOn
    (P.curve_cont 0 0).continuousOn
  refine ⟨max 1 (growth P * D + C + 1),zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro t ht z hz
  have a := (0 : Force T).dist_go P (left_mem_Icc.mpr (ht.1.trans ht.2)) ht z 0
  rw [Force.zero_go,dist_zero_right,dist_eq_norm] at a
  refine lt_of_lt_of_le ?_ (le_max_right ..)
  have u := (a.trans (mul_le_mul_of_nonneg_left hz (growth_pos P).le))
  unfold growth
  linarith [h t ht,norm_sub_norm_le (P.move 0 t z) (P.move 0 t 0)]

theorem all_times (ha : H.cost ≤ Q) {z w : PhasePoint}
    (hu : u ∈ Icc 0 T) (e : dist (H.go P 0 u z) (P.move 0 u w) ≤ Q)
    (ht : t ∈ Icc 0 T) :
    dist (H.go P 0 t z) (P.move 0 t w) ≤ 2*growth P*Q := by
  have m := left_mem_Icc.mpr (ht.1.trans ht.2)
  have l := H.stability_pair P hu ht (H.go P 0 u z) (P.move 0 u w)
  rw [H.go_comp P m hu ht,P.move_comp m hu ht] at l
  exact l.trans ((mul_le_mul_of_nonneg_right (add_le_add e ha) (growth_pos P).le).trans_eq (by ring))

theorem visits_sub (ha : H.cost ≤ Q) (hq : Q ≤ D) (b : K ⊆ closedBall 0 D)
    (h : ∀ t ∈ Icc 0 T, ∀ z : PhasePoint, ‖z‖ ≤ D → ‖P.move 0 t z‖ < R) :
    visitsTwo P H K d p q Q ⊆ encounters P H 0 K (R+2*growth P*D) d p q (2*growth P*Q) := by
  rintro z ⟨m,l,⟨u,hu,e⟩,v⟩
  refine ⟨m,l,?_,v⟩
  intro t ht
  have w := h t ht _ (mem_closedBall_zero_iff.mp (b l))
  have g := all_times ha hu e ht
  have x := g.trans (mul_le_mul_of_nonneg_left hq (by positivity [growth_pos P]))
  have a := norm_sub_norm_le (H.go P 0 t z.1) (P.move 0 t z.2)
  rw [dist_eq_norm] at x
  rw [Force.zero_go]
  exact ⟨(norm_snd_le _).trans_lt (by linarith),
    lt_add_of_lt_of_nonneg w (by positivity [growth_pos P,H.cost_nn.trans (ha.trans hq)]),
    (le_max_right ..).trans g⟩

/-- Phase-volume bound at the scale of the relative phase. The radii may
have different sizes. The lag restriction does not prescribe their order. -/
theorem integrated_two_free (h : returnCondition W P) (S : Threshold W μ)
    (ht : 0 ≤ T) (hd : 0 < d) (hD : 0 < D) (he : 0 < η) (hB : 0 < B) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ K : Set PhasePoint, IsCompact K → K ⊆ closedBall 0 D →
    Buffered S c n K → ∀ (H : Force T) (p q Q : ℝ), H.cost ≤ Q → 0 < Q → Q ≤ D →
      0 < p → p ≤ D*Q → (n:ℝ)^(-B) ≤ q → q ≤ D*Q →
    volume (visitsTwo P H K d p q Q) ≠ ⊤ ∧
    volume.real (visitsTwo P H K d p q Q) ≤
        (n:ℝ)^η * Q^2*p^2*q^2*(1+H.cost/q)^((3:ℝ)/2) := by
  obtain ⟨R,rp,v⟩ := reference_range P D
  let L := 2*growth P
  have lp : 0 < L := by unfold L; positivity [growth_pos P]
  have ll : 1 ≤ L := by unfold L; linarith [growth_one P ht]
  have y := two_visits h S (show 0 < R+L*D by positivity) hd
    (show 0 < L*D by positivity) (half_pos he) hB hc
  filter_upwards [y,absorb_constant (L^2) he,eventually_gt_atTop 0] with n a g n₁ K m b j H p q Q k qp qu pp pu ql qh
  have hn : 0 < (n:ℝ) := by exact_mod_cast n₁
  have q₀ := (Real.rpow_pos_of_pos hn _).trans_le ql
  have t := visits_sub (P:=P) (p:=p) (q:=q) (d:=d) k qu b v
  have m' := mul_le_mul (le_mul_of_one_le_left hD.le ll)
    (le_mul_of_one_le_left qp.le ll) qp.le (by positivity)
  obtain ⟨f,o⟩ := a K m j H p q (L*Q) (mul_pos lp qp) (mul_le_mul_of_nonneg_left qu lp.le)
    pp (pu.trans m') ql (qh.trans m')
  refine ⟨ne_top_of_le_ne_top f (measure_mono t),(measureReal_mono t f).trans (o.trans ?_)⟩
  rw [mul_pow,← mul_assoc,mul_comm _ (L^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right g (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
    (multiplier_pos H q₀).le

end Chart

end Returns
end
end CoulombR12
