import CoulombR3.Section2.RoughShortReturn
open MeasureTheory Set
open scoped Interval ENNReal
namespace CoulombR3.Section2.PhaseChain
open CoulombR3.Section1
variable {B : RoughSpatialField} {a T s m l : ℝ} {F : PhasePoint → PhasePoint}

theorem length_eq (h : PhaseChain B (-a) T true s m l F) : l = |m-s| := by
  induction h with
  | leg => rfl
  | @join s b m l r F G _ _ v mono h1 h2 =>
    rw [h1,h2]
    rcases mem_uIcc.mp (mono rfl) with ⟨h,k⟩|⟨h,k⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr k),
        abs_of_nonneg (sub_nonneg.mpr (h.trans k))]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr k),abs_of_nonpos (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
    ring

def route (B : RoughSpatialField) (a T s m t : ℝ) : Prop :=
  m ∈ uIcc s t ∨ (|t-m| ≤ |m-s| / 2 ∧
    Real.exp (max 1 B.lip * (T - (-a))) ^ 2 * |t-m| ≤ |m-s| / 4)

theorem final_leg (H : RoughShortField B a T) (h : PhaseChain B (-a) T true s m l F)
    (hs : s ∈ Icc (-a) T) (hm : m ∈ Icc (-a) T) {t : ℝ} (ht : t ∈ Icc (-a) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-a) T)) (z : PhasePoint) (x u v : R3)
    (hr : route B a T s m t) :
    let G := (B.flow hm hg).atPhase
    (1 / 3 : ℝ) * |t-s| * ‖u-v‖ ≤
      ‖(G (F (x,u) + z) t).1 - (G (F (x,v) + z) t).1‖ := by
  intro G
  rcases hr with ho | ⟨hn,he⟩
  · apply le_trans _ ((h.join (.leg hm ht hg) z (fun _ => ho)).expansion H x u v)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)) (norm_nonneg _)
  have hp : (14 / 15 : ℝ) * |m-s| * ‖u-v‖ ≤
      ‖(F (x,u) + z).1 - (F (x,v) + z).1‖ := by
    simpa only [Prod.fst_add,add_sub_add_right_eq_sub] using h.expansion H x u v
  have hq : ‖F (x,u) + z - (F (x,v) + z)‖ ≤
      Real.exp (max 1 B.lip * (T - (-a))) * ‖u-v‖ := by
    rw [add_sub_add_right_eq_sub,mul_comm]
    apply (h.both_lip (x,u) (x,v)).1.trans
    have h₀ : ‖((x,u) : PhasePoint)-(x,v)‖ = ‖u-v‖ := by
      change ‖((x-x,u-v) : PhasePoint)‖ = _
      simp [Prod.norm_def]
    rw [h₀,h.length_eq]
    have hK : 0 ≤ max 1 B.lip := zero_le_one.trans (le_max_left ..)
    gcongr
    exact abs_le.mpr ⟨by linarith [hm.1,hs.2],by linarith [hm.2,hs.1]⟩
  exact B.short_last_return hm ht hg _ _ (norm_nonneg _) hp hq hn (by rwa [← pow_two])

theorem hitcost (H : RoughShortField B a T) (h : PhaseChain B (-a) T true s m l F)
    (hs : s ∈ Icc (-a) T) (hm : m ∈ Icc (-a) T)
    {g : ℝ → R3} (hg : IntegrableOn g (Icc (-a) T)) (z : PhasePoint) (x : R3)
    {μ : Measure R3} {A : ℝ} (hA : 0 ≤ A)
    (hμ : ∀ v : R3, ∀ r : ℝ, 0 ≤ r → μ (Metric.closedBall v r) ≤ ENNReal.ofReal (A*r^2))
    {S : Set R3} {I : Set ℝ} {Z : ℝ → R3} {D p V : ℝ}
    (hp : 0 < p) (hd : p ≤ D) (hv : 0 ≤ V)
    (hi : I ⊆ Icc (-a) T) (hr : ∀ t ∈ I, route B a T s m t) :
    let X := fun u t => ((B.flow hm hg).atPhase (F (x,u) + z) t).1
    (∀ u ∈ S, ∀ t ∈ I, ∀ r ∈ I, ‖X u t - X u r‖ ≤ V * |t-r|) →
    (∀ t ∈ I, ∀ r ∈ I, ‖Z t - Z r‖ ≤ V * |t-r|) →
    μ {u | u ∈ S ∧ ∃ t ∈ I, D ≤ |t-s| ∧ ‖X u t - Z t‖ ≤ p} ≤
      ENNReal.ofReal (8 * A * ((2 + 2 * V) / (1/3)) ^ 2 * (p / D)) := by
  intro X hX hZ
  exact later_encounter_measure_restricted_le (X:=X) hA hμ hp hd (by norm_num : (0:ℝ) < 1/3) hv
    (fun u v t ht => h.final_leg H hs hm (hi ht) hg z x u v (hr t ht)) hX hZ
end CoulombR3.Section2.PhaseChain


