import CoulombR12.Returns.Dated
import CoulombR12.Returns.Duration

/-! A hit at both dates supplies a full rectangle of pairs of dates.
The observation may precede the launch. -/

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

variable (P : Density T) (H G : Force T) (z : Twin)

def gap (r : ℝ) := dist (H.go P 0 r z.1).1 (G.go P 0 r z.2).1

lemma gap_move {Q : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    (v : ∀ r ∈ Icc 0 T, dist (H.go P 0 r z.1).2 (G.go P 0 r z.2).2 ≤ Q) :
    gap P H G z t ≤ gap P H G z s + Q*|t-s| := by
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  let x (u : ℝ) := H.go P 0 u z.1
  let y (u : ℝ) := G.go P 0 u z.2
  have cx : Continuous x := H.continuous_go P continuous_const continuous_id continuous_const
  have cy : Continuous y := G.continuous_go P continuous_const continuous_id continuous_const
  have b : ‖((x t).1-(y t).1) - ((x s).1-(y s).1)‖ ≤ Q*|t-s| := by
    rw [sub_sub_sub_comm,H.pos_step P h₀ hs ht,G.pos_step P h₀ hs ht,
      ← intervalIntegral.integral_sub (cx.snd.intervalIntegrable _ _) (cy.snd.intervalIntegrable _ _)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    rw [← dist_eq_norm]
    exact v r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))
  unfold gap
  rw [dist_eq_norm,dist_eq_norm]
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans b)

lemma record_of_hit (m : z.1 ∈ K) (l : z.2 ∈ K)
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (lag : d ≤ |t-s|)
    (v : ‖(H.go P 0 s z.1).2‖ < R) (w : ‖G.go P 0 s z.2‖ < R)
    (a : gap P H G z s < p) (b : gap P H G z t ≤ q) :
    (z,s,t) ∈ record P H G K R d p q := by
  let X := H.go P 0 s z.1
  let Y := G.go P 0 s z.2
  let r := initial P H G (z,s,t)
  have f : front r = X := Prod.ext (show Y.1+(X.1-Y.1) = X.1 by abel) rfl
  have g : back r = Y := Prod.ext (add_zero Y.1) rfl
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  have h : r ∈ fits P H G K q := by
    change dist (H.go P s t (front r)).1 (G.go P s t (back r)).1 ≤ q ∧
      H.go P s 0 (front r) ∈ K ∧ G.go P s 0 (back r) ∈ K
    rw [f,g,H.go_comp P h₀ hs ht,G.go_comp P h₀ hs ht,
      H.go_comp P h₀ hs h₀,G.go_comp P h₀ hs h₀,H.go_self P h₀,G.go_self P h₀]
    exact ⟨b,m,l⟩
  refine ⟨h,mem_ball_zero_iff.mpr ?_,⟨lag,⟨hs,mem_ball_zero_iff.mpr ?_⟩,ht⟩,
    mem_ball_zero_iff.mpr v,mem_ball_zero_iff.mpr ?_⟩
  · rwa [show r.1 = X.1-Y.1 from rfl,← dist_eq_norm]
  · exact (norm_fst_le Y).trans_lt w
  · exact (norm_snd_le Y).trans_lt w

lemma lag_reduce {s t a b j : ℝ} (d₀ : d ≤ |t-s|) (ja : |a-s| ≤ j)
    (jb : |b-t| ≤ j) (ju : j ≤ d/4) : d/2 ≤ |b-a| := by
  rw [← Real.dist_eq] at d₀ ja jb ⊢
  linarith [dist_triangle4 t b a s,dist_comm b t]

/-- The factor 1/4 is only for preserving a positive fraction of the lag. -/
lemma persistence_window {Q D p d : ℝ} (qp : 0 < Q) (hp : 0 < p)
    (u : p ≤ D*Q) (dp : 0 < d) (bp : 0 < D) :
    0 < min (d/(4*D)) (1:ℝ) * p / Q ∧ min (d/(4*D)) (1:ℝ) * p / Q ≤ d/4 ∧
      Q * (min (d/(4*D)) (1:ℝ) * p / Q) ≤ p := by
  refine ⟨by positivity,(div_le_iff₀ qp).mpr ?_,?_⟩
  · refine (mul_le_mul (min_le_left ..) u hp.le (by positivity)).trans_eq ?_
    field_simp
  rw [mul_div_cancel₀ _ qp.ne']
  exact mul_le_of_le_one_left hp.le (min_le_right ..)

def encounters (K : Set PhasePoint) (R d p q Q : ℝ) := {x : Twin |
  x.1 ∈ K ∧ x.2 ∈ K ∧
  (∀ u ∈ Icc 0 T, ‖(H.go P 0 u x.1).2‖ < R ∧ ‖G.go P 0 u x.2‖ < R ∧
    dist (H.go P 0 u x.1).2 (G.go P 0 u x.2).2 ≤ Q) ∧
  ∃ s ∈ Icc 0 T, ∃ t ∈ Icc 0 T, d ≤ |t-s| ∧ gap P H G x s ≤ p ∧ gap P H G x t ≤ q}

lemma rectangle {Q : ℝ} (qp : 0 < Q) (hp : 0 < p) (hq : 0 < q)
    (up : p ≤ D*Q) (uq : q ≤ D*Q) (dp : 0 < d) (bp : 0 < D)
    (e : z ∈ encounters P H G K R d p q Q) :
    let c := min (d/(4*D)) (1:ℝ)
    ∃ a b x y : ℝ, c * p / Q ≤ b-a ∧ c * q / Q ≤ y-x ∧
      Icc a b ×ˢ Icc x y ⊆ Prod.mk z ⁻¹' record P H G K R (d/2) (3*p) (2*q) := by
  obtain ⟨m,l,v,s,hs,t,ht,g,a,b⟩ := e
  obtain ⟨_,l₁,k₁⟩ := persistence_window qp hp up dp bp
  obtain ⟨_,l₂,k₂⟩ := persistence_window qp hq uq dp bp
  obtain ⟨r,u,r₁,u₁,a₁,f⟩ := inward_interval ht hs
    (by rwa [abs_sub_comm]) (l₁.trans (by linarith : d/4 ≤ d/2))
  obtain ⟨w,x,w₁,x₁,b₁,j⟩ := inward_interval hs ht g (l₂.trans (by linarith : d/4 ≤ d/2))
  refine ⟨r,u,w,x,a₁,b₁,?_⟩
  rintro ⟨s',t'⟩ ⟨i,k⟩
  have hs' := Icc_subset_Icc r₁ u₁ i
  have ht' := Icc_subset_Icc w₁ x₁ k
  have da := (f s' i).2
  have db := (j t' k).2
  refine record_of_hit P H G z m l hs' ht' (lag_reduce g (da.trans l₁) (db.trans l₂) le_rfl)
    (v s' hs').1 (v s' hs').2.1 ?_ ?_
  · apply (gap_move P H G z hs hs' (fun r hr => (v r hr).2.2)).trans_lt
    linarith [(mul_le_mul_of_nonneg_left da qp.le).trans k₁]
  apply (gap_move P H G z ht ht' (fun r hr => (v r hr).2.2)).trans
  linarith [(mul_le_mul_of_nonneg_left db qp.le).trans k₂]

end Chart

end Returns
end
end CoulombR12
