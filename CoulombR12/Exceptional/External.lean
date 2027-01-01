import CoulombR12.Exceptional.Traces

/-! A prescribed impulse concentrated on finitely many short windows.
The launch date is arbitrary, including a date in the interior. -/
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

namespace Application
variable {D b : ℝ} {Z : Curve} {Y : ℝ → PhasePoint} {I : Set ℝ} {z : PhasePoint}
    {m n k : ℕ}
attribute [local irreducible] Density.move


variable (P : Density T) (H : Force T)
attribute [local irreducible] Force.go

lemma go_vel (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (z : PhasePoint) :
    (H.go P s u z).2 - (H.go P s t z).2 =
      ∫ r in t..u, accel P (fun y => H.go P s y z) r + H.g r := by
  let B := Window.canonical P
  let w := H.go P s t z
  let U := B.flow ht H.int
  have i := ((B.phase_integrable H.int (U.continuousOn w)).mono_set
    (uIcc_subset_Icc ht hu)).intervalIntegrable
  have e := congrArg (ContinuousLinearMap.snd ℝ R3 R3) (U.equation w u hu)
  rw [map_add,← ContinuousLinearMap.intervalIntegral_comp_comm _ i,add_comm] at e
  have q : (U.atPhase w u).2 - w.2 =
      ∫ r in t..u, B.value r (U.atPhase w r).1 + H.g r :=
    sub_eq_iff_eq_add.mpr e
  have id (x : ℝ) (hx : x ∈ Icc 0 T) : U.atPhase w x = H.go P s x z :=
    (H.go_eq P ht hx w).symm.trans (H.go_comp P hs ht hx z)
  rw [id u hu] at q
  refine q.trans (intervalIntegral.integral_congr fun r hr => ?_)
  have h := uIcc_subset_Icc ht hu hr
  simp only [id r h,B,Window.canonical,RoughFieldData.extend,ite_eq_left h,accel]

lemma move_bound (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hz : ‖z‖ ≤ L) :
    ‖P.move s t z‖ ≤ domainSize P L := by
  have m := P.m_nonneg
  have n := hs.1.trans hs.2
  have ln := (norm_nonneg _).trans hz
  have u := (norm_snd_le _).trans hz
  have v := P.pos_dist hs hs ht u
  rw [P.move_self hs,dist_eq_norm] at v
  rw [Prod.norm_def]
  refine max_le ?_ ((P.speed hs ht u).trans (domain_speed P n ln).le)
  unfold domainSize
  have c := add_nonneg ln (mul_nonneg m n)
  have i : |t-s| ≤ T := abs_le.mpr ⟨by linarith [hs.2,ht.1],by linarith [hs.1,ht.2]⟩
  linarith [norm_sub_norm_le (P.move s t z).1 z.1,(norm_fst_le _).trans hz,
    mul_le_mul_of_nonneg_left i c]

theorem forced (hs : s ∈ Icc 0 T) (hz : ‖z‖ ≤ L) (hc : H.cost ≤ C) :
    Track (fun t => H.go P s t z) T (domainSize P L + C*growth P) := by
  refine ⟨(H.continuous_go P continuous_const continuous_id continuous_const).continuousOn,
    ?_,fun t ht u hu => H.pos_step P hs ht hu z⟩
  intro t ht
  have e := (H.stability P hs ht z).trans (mul_le_mul_of_nonneg_right hc (growth_pos P).le)
  rw [dist_eq_norm] at e
  linarith only [e,move_bound P hs ht hz,norm_sub_norm_le (H.go P s t z) (P.move s t z)]

theorem tail_defect (hs : s ∈ Icc 0 T) (z : PhasePoint)
    (h : Icc a b ⊆ Icc 0 T) (j : Disjoint (Icc a b) I)
    (tail : (∫ t in Icc 0 T \ I, ‖H.g t‖) ≤ A) :
    Defect P (fun t => H.go P s t z) (Icc a b) A := by
  have c : ContinuousOn (fun t => H.go P s t z) (Icc a b) :=
    (H.continuous_go P continuous_const continuous_id continuous_const).continuousOn
  refine ⟨c,fun t ht u hu => H.pos_step P hs (h ht) (h hu) z,?_⟩
  intro t ht u hu
  have i := uIcc_subset_Icc ht hu
  have l := i.trans h
  have r : uIoc t u ⊆ Icc 0 T \ I :=
    fun _ hr => ⟨l (uIoc_subset_uIcc hr),disjoint_left.mp j (i (uIoc_subset_uIcc hr))⟩
  rw [go_vel P H hs (h ht) (h hu),intervalIntegral.integral_add
    ((ca P c h).mono i).intervalIntegrable (H.int.mono_set l).intervalIntegrable,
    add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    ((setIntegral_mono_set (H.int.mono_set (sdiff_subset (s:=Icc 0 T) (t:=I))).norm
      (Eventually.of_forall fun _ => norm_nonneg _) r.eventuallySubset).trans tail)

theorem external_target (hs : s ∈ Icc 0 T) (hz : ‖z‖ ≤ L) (hc : H.cost ≤ C)
    (rp : 0 < r) (w : CoveredByIntervals I n r)
    (tail : (∫ t in Icc 0 T \ I, ‖H.g t‖) ≤ A)
    (dn : domainSize P L+C*growth P ≤ D)
    (d : domainSize P (domainSize P L+C*growth P) ≤ D)
    (room : A*growth P ≤ D*p^(0.45:ℝ))
    (len : n*(3*r) ≤ D*p^(0.45:ℝ)) :
    ∃ Z ∈ good P D p (2^n), ∀ t ∈ Icc 0 T, Z t = (H.go P s t z).1 := by
  let h := forced P H hs hz hc
  have tn := hs.1.trans hs.2
  refine ⟨h.trace tn,h.good_of_cut tn dn d rp w
    ((integral_nonneg fun _ => norm_nonneg _).trans tail) room len ?_,
    fun _ ht => h.trace_eq tn ht⟩
  exact fun _ _ a _ b j => tail_defect P H hs z (Icc_subset_Icc a b) j tail

end Application

end Exceptional
end
end CoulombR12
