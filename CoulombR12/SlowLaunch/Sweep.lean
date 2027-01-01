import CoulombR12.SlowLaunch.Return

/-! The integrated velocity law of a full-phase near hit costs O(r), including the singularity at zero relative velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.SlowLaunch
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Exceptional CoulombR3.Section2.Background
open scoped Interval
attribute [local irreducible] Density.move
variable {T a b t s u C D r p N R δ B : ℝ} {P : Density T}
    {v w : R3} {z : PhasePoint} {X Y : ℝ → PhasePoint}
    {A : ℝ → ℝ}

open Exceptional.Rank
def price (P : Density T) (D : ℝ) :=
  (2*extent P D+1) * (257*unitBallVolumeR3*(2*growth P)^2)

lemma price_nn (P : Density T) (tn : 0 ≤ T) (dn : 0 ≤ D) : 0 ≤ price P D := by
  unfold price
  positivity [extent_nn P tn dn,unitBallVolumeR3_nonneg]

lemma slice (h : Fork.Parent T D Y) (ha : a ∈ Icc 0 T) (rp : 0 < r) (ru : r ≤ 1)
    (X : ℝ → PhasePoint) (P : Density T) (R : ℝ) :
    roughPinVelocityLaw R (Prod.mk a ⁻¹' meet P X Y r) ≤ ENNReal.ofReal (price P D*r) := by
  obtain ⟨A,sig⟩ := clock P h
  let K := extent P D
  let G := grid K r
  let E (i : ℕ) := {v : R3 | ∃ t ∈ Icc 0 T, cell K r (A t) = i ∧
    dist (P.move a t (Probe.origin X 0 a v)) (Y t) ≤ r}
  have sub : (Prod.mk a ⁻¹' meet P X Y r) ⊆ ⋃ i ∈ G, E i := by
    rintro v ⟨_,t,ht,b⟩
    exact mem_iUnion₂.mpr ⟨_,cell_mem (sig.1 _ ht) rp,t,ht,rfl,b⟩
  have bound (i : ℕ) :
      roughPinVelocityLaw R (E i) ≤ ENNReal.ofReal (257*unitBallVolumeR3*(2*growth P*r)^2) := by
    rcases (E i).eq_empty_or_nonempty with e|⟨v,s,hs,c,_⟩
    · rw [e,measure_empty];exact bot_le
    refine (measure_mono ?_).trans (Probe.cap R (back P X Y a s) _
      (by positivity [growth_pos P] : 0 ≤ 2*growth P*r))
    rintro w ⟨t,ht,d,z⟩
    have u := cell_dist (sig.1 t ht) (sig.1 s hs) rp (d.trans c.symm)
    have b := local_back (X:=X) sig ha ht hs u
    exact mem_closedBall.mpr ((dist_triangle ..).trans
      ((add_le_add (back_close ha ht z) b).trans_eq (by ring)))
  refine (measure_mono sub).trans ((measure_biUnion_finset_le G E).trans
    ((Finset.sum_le_sum (fun i _ => bound i)).trans ?_))
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right
    (card_grid (extent_nn P (ha.1.trans ha.2) h.nn) rp ru)
    (by positivity [unitBallVolumeR3_nonneg])).trans_eq ?_
  unfold price
  field_simp

theorem total (P : Density T) (x : Continuous X) (h : Fork.Parent T D Y)
    (rp : 0 < r) (ru : r ≤ 1) (R₀ : 0 < R) :
    Fork.law T R (meet P X Y r) ≤ ENNReal.ofReal (price P D*r) * ENNReal.ofReal T := by
  have := Fork.velocity_finite R₀
  have e : Fork.law T R ≤ volume.prod (roughPinVelocityLaw R) :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  rw [show ENNReal.ofReal T = volume (Icc (0:ℝ) T) by rw [Real.volume_Icc,sub_zero] ]
  exact (e _).trans (Fork.rows (measurable P x h.cont r) measurableSet_Icc
    (fun _ i => i.1) (fun _ a => slice h a rp ru X P R))

end
end CoulombR12.SlowLaunch
