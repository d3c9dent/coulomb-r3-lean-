import CoulombR12.Exceptional.Packing

/-! The last packing step of (exception:smallu). Measurability of the
existential set of centres is not required for the volume inequality. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000
namespace Exceptional
open Returns
variable {T R s t u a d p q r A c η δ L C : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint}


theorem tiny {α : ℝ} (a : 0 < α) (C : ℝ) (cp : 0 < c) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, C * p^α < c := by
  have h : Continuous (fun p : ℝ => C * p^α) :=
    continuous_const.mul (continuous_id'.rpow_const fun _ => Or.inr a.le)
  have b := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  exact b.eventually (gt_mem_nhds (by simp [Real.zero_rpow a.ne',cp]))

theorem scale_small {α β : ℝ} (a : β < α) (C : ℝ) (cp : 0 < c) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, C*p^α < c*p^β := by
  filter_upwards [tiny (sub_pos.mpr a) C cp,self_mem_nhdsWithin] with p h hp
  have t : 0 < p := hp
  rw [Real.rpow_sub t,mul_div_assoc',div_lt_iff₀ (Real.rpow_pos_of_pos t _)] at h
  exact h

theorem balls_cover {U : Set R3} {F : Finset R3} (rp : 0 < r)
    (g : U ⊆ ⋃ x ∈ F, ball x r) :
    volume U ≠ ⊤ ∧ volume.real U ≤ (F.card:ℝ) * (r^3 * unitBallVolumeR3) := by
  have h : volume (⋃ x ∈ F, ball x r) < ⊤ :=
    measure_biUnion_lt_top F.finite_toSet (fun _ _ => measure_ball_lt_top)
  refine ⟨((measure_mono g).trans_lt h).ne,?_⟩
  refine ((measureReal_mono g h.ne).trans
    (measureReal_biUnion_finset_le F (fun x => ball x r))).trans_eq ?_
  simp only [volume_real_ball_R3 _ rp.le,Finset.sum_const,nsmul_eq_mul]

def storeSize (R : ℝ) := (velocities R).real univ + 1
def packConstant (R : ℝ) := 2*(storeSize R)^2 * unitBallVolumeR3

theorem store_pos (R : ℝ) : 0 < storeSize R := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
theorem pack_nn (R : ℝ) : 0 ≤ packConstant R :=
  mul_nonneg (by positivity) unitBallVolumeR3_nonneg

theorem shared_packing {U : Set R3} (S : U → Set R3) (rp : 0 < r) (ap : 0 < A)
    (m : ∀ u, MeasurableSet (S u)) (mass : ∀ u, A ≤ (velocities R).real (S u))
    (qn : 0 ≤ q) (common : ∀ u v : U, r ≤ dist u.val v.val →
      (velocities R).real (S u ∩ S v) ≤ q)
    (small : 2*storeSize R*q ≤ A^2) :
    volume U ≠ ⊤ ∧ volume.real U ≤ packConstant R * r^3 / A^2 := by
  let C := 2*(storeSize R)^2 / A^2
  have b (F : Finset R3) (s : (↑F : Set R3) ⊆ U)
      (z : (↑F : Set R3).Pairwise (fun x y => r ≤ dist x y)) :
      (F.card:ℝ) ≤ C := by
    let f : F → U := fun x => ⟨x.1,s x.2⟩
    have h := pack_bound (fun x : F => S (f x)) (fun _ => m _)
      (le_add_of_nonneg_right zero_le_one) (store_pos R) ap (fun _ => mass _) qn
      (fun i j ne => common _ _ (z i.2 j.2 (fun e => ne (Subtype.ext e)))) small
    rw [Fintype.card_coe] at h
    exact (le_div_iff₀ (by positivity : 0 < A^2)).mpr h
  obtain ⟨F,l,g⟩ := greedy rp b
  obtain ⟨i,h⟩ := balls_cover rp g
  refine ⟨i,h.trans ((mul_le_mul_of_nonneg_right l
    (mul_nonneg (pow_nonneg rp.le 3) unitBallVolumeR3_nonneg)).trans_eq ?_)⟩
  unfold C packConstant
  ring

theorem small_u (R C : ℝ) (cn : 0 ≤ C) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ (U : Set R3) (S : U → Set R3),
    (∀ u, MeasurableSet (S u)) → (∀ u, p^(0.000025:ℝ) ≤ (velocities R).real (S u)) →
    (∀ u v : U, p^(0.36:ℝ) ≤ dist u.val v.val →
      (velocities R).real (S u ∩ S v) ≤ C * p^(0.01:ℝ)) →
    volume U ≠ ⊤ ∧ volume.real U ≤ packConstant R * p^(1.07995:ℝ) := by
  have e := scale_small (by norm_num : (0.00005:ℝ) < 0.01)
    (2*storeSize R*C) zero_lt_one
  filter_upwards [e,self_mem_nhdsWithin] with p h pp U S m a b
  have hp : 0 < p := pp
  have s : 2*storeSize R*(C*p^(0.01:ℝ)) ≤ (p^(0.000025:ℝ))^2 := by
    rw [←mul_assoc,←Real.rpow_mul_natCast hp.le]
    norm_num at h ⊢
    exact h.le
  obtain ⟨i,g⟩ := shared_packing S (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp _)
    m a (by positivity) b s
  refine ⟨i,g.trans_eq ?_⟩
  rw [←Real.rpow_mul_natCast hp.le,←Real.rpow_mul_natCast hp.le,mul_div_assoc,←Real.rpow_sub hp]
  norm_num

end Exceptional
end
end CoulombR12
