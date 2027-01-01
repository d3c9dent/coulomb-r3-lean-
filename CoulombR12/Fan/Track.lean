import CoulombR12.Fan.Aggregate
import CoulombR3.Section2.FanWordGeometry
import CoulombR12.Initial.Original

/-! Common velocity and variation estimates for a trajectory used as the fixed end of an ordinary edge. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

def free (B : IntervalBackground) (z : PhasePoint) (t : ℝ) := B.Φ t z

def speed (b : ℝ) (x y : PhasePoint) := min 1 (max (Real.sqrt b) ‖x.2-y.2‖)

def hits (s b : ℝ) (X Y : ℝ → PhasePoint) :=
  ∃ t ∈ Icc 0 s, fanHitScore b (X t) (Y t) < 5*b

theorem flip : hits s b X Y ↔ hits s b Y X := by
  simp only [hits,fanHitScore,norm_sub_rev (X _).1 (Y _).1,norm_sub_rev (X _).2 (Y _).2]

private lemma continuous_fanHitScore (b : ℝ) :
    Continuous (fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) := by
  unfold fanHitScore
  fun_prop

theorem hit_meas {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ → PhasePoint} (sn : 0 ≤ s)
    (m : ∀ t, Measurable fun w => f w t) (o : ∀ t, Measurable fun w => g w t)
    (c : ∀ w, ContinuousOn (f w) (Icc 0 s)) (e : ∀ w, ContinuousOn (g w) (Icc 0 s)) :
    MeasurableSet {w | hits s b (f w) (g w)} := by
  unfold hits
  apply measurableSet_exists_strict_prefix_hit
    (score := fun w t => fanHitScore b (f w t) (g w t)) sn
  · intro t
    change Measurable ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘
      (fun w => (f w t,g w t)))
    exact (continuous_fanHitScore b).measurable.comp ((m t).prodMk (o t))
  · intro w
    change ContinuousOn ((fun z : PhasePoint × PhasePoint => fanHitScore b z.1 z.2) ∘
      (fun t => (f w t,g w t))) (Icc 0 s)
    exact (continuous_fanHitScore b).comp_continuousOn ((c w).prodMk (e w))

structure Track (s b R : ℝ) (X : ℝ → PhasePoint) : Prop where
  meas : Measurable X
  cont : ContinuousOn X (Icc 0 s)
  speed : ∀ t ∈ Icc 0 s, ‖(X t).2‖ ≤ R
  integral : ∀ t ∈ Icc 0 s, ∀ v ∈ Icc 0 s, (X v).1 - (X t).1 = ∫ a in t..v, (X a).2
  cut : ∀ Q ∈ Icc (Real.sqrt b) 1,
      ∃ (n : ℕ) (l r : Fin n → ℝ), (n : ℝ) ≤ (2+R) / Q ∧
        (∀ a, Icc (l a) (r a) ⊆ Icc 0 s ∧ l a ≤ r a ∧ r a - l a ≤ Q ∧
          ∀ t ∈ Icc (l a) (r a), ∀ u ∈ Icc (l a) (r a), ‖(X u).2 - (X t).2‖ ≤ 3 * Q) ∧
        ∀ t ∈ Icc 0 s, ∃ a, t ∈ Icc (l a) (r a)

lemma Track.lip (h : Track s b R X) (ht : t ∈ Icc 0 s) (hu : u ∈ Icc 0 s) :
    dist (X u).1 (X t).1 ≤ R * |u-t| := by
  rw [dist_eq_norm,h.integral t ht u hu]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    fun v hv => h.speed v (uIcc_subset_Icc ht hu (uIoc_subset_uIcc hv))

theorem free_meas (B : IntervalBackground) (t : ℝ) : Measurable fun z => free B z t :=
  B.hΦ_joint.comp (measurable_const.prodMk measurable_id)

theorem free_cont (hs : s ≤ B.T) (z : PhasePoint) : ContinuousOn (free B z) (Icc 0 s) :=
  ((B.hΦ_cont_pos z).prodMk (B.hΦ_cont_vel z)).mono (Icc_subset_Icc le_rfl hs)

theorem movable (hs : s ∈ Icc 0 B.T) (hb : 0 < b) (hR : B.C0 + B.Emax ≤ R)
    (hz : ‖z.1‖ + ‖z.2‖ ≤ B.C0) : Track s b R (free B z) := by
  refine ⟨B.hΦ_joint.comp (measurable_id.prodMk measurable_const),free_cont hs.2 z,
    fun _ ht => (fan_characteristic_speed_bound B.toVlasovBackground z hz
      (Icc_subset_Icc le_rfl hs.2 ht)).trans hR,
    fan_characteristic_position_eq B.toVlasovBackground z hs.2,?_⟩
  intro Q h
  have e := (Real.sqrt_pos.mpr hb).trans_le h.1
  obtain ⟨k,l,r,m,j⟩ := fan_characteristic_time_cells B.toVlasovBackground z hs e h.2
  exact ⟨k,l,r,m.trans (div_le_div_of_nonneg_right (by linarith [B.hC0]) e.le),j⟩

theorem fixed {e : FanEndpointPair} {b₀ : ℝ} (h0 : 0 ≤ e.time)
    (he : IsNetGroup B.E B.L0 B.C0 B.Emax b₀ N e.time e.group.cls e.group)
    (hk : e.size ≤ k) (hR : TestGroup.gmConst k 1 B.C0 B.Emax ≤ R)
    (hT : e.time ≤ B.T) (hb : 0 < b) (hl : b₀ ≤ Real.sqrt b) (i : Fin e.size) :
    Track e.time b R (e.clampedPhase i) := by
  have c := e.clampedPhase_continuous i h0 he.2.1 rfl
  obtain ⟨g,a,_⟩ := e.clampedPhase_bounds B.toVlasovBackground he hk hR i
  refine ⟨c.measurable,c.continuousOn,fun t ht => (g t ht).2,a,?_⟩
  intro Q h
  have j := (Real.sqrt_pos.mpr hb).trans_le h.1
  obtain ⟨n,l,r,v,f,w⟩ := FanEndpointPair.time_cells (B:=B.toVlasovBackground) h0 he j h.2
    (hl.trans h.1) hk i
  refine ⟨n,l,r,v.trans (div_le_div_of_nonneg_right
    (by linarith [B.hT_le_one]) j.le),fun a => ⟨(f a).1,(f a).2.1,(f a).2.2.1,?_⟩,w⟩
  intro t ht u hu
  simpa only [FanEndpointPair.clampedPhase,fanClamp_eq ((f a).1 ht),fanClamp_eq ((f a).1 hu)]
    using (f a).2.2.2 t ht u hu

end
end CoulombR12.Fan
