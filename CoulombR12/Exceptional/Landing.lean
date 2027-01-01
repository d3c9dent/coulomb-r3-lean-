import CoulombR12.Exceptional.Slow

/-! The hit event and the (unrestricted) velocity integral of the
exceptional-launch proposition. -/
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

variable {D : ℝ} {l : Launch} {v : R3} {Z : ℝ → R3} {I : Set ℝ} {S : Set R3}
variable {z z' : PhasePoint} {x w : R3} {b : ℝ}
attribute [local irreducible] Density.move
variable {q₀ : Site} {J : Set ℝ}
variable {Y : Piece} {n m : ℕ} {Z₀ : Curve}
variable {F : Finset ℝ} {B : ListOf m} {q₁ : Site}

def landing (P : Density T) (K : Set PhasePoint) (Z : ℝ → R3) (d p : ℝ) (z : PhasePoint) :=
  {e : Launch | e.2 ∈ contacts P K (site P z e.1).1 Z d p (Icc 0 T)}

def mass (P : Density T) (K : Set PhasePoint) (Z : ℝ → R3) (d p : ℝ) (z : PhasePoint) :=
  ∫ a in Icc 0 T, volume.real (contacts P K (site P z a).1 Z d p (Icc 0 T))

def motion (P : Density T) (R : ℝ) (z : PhasePoint) : Prop :=
  ∀ a ∈ Icc 0 T, ‖(P.move 0 a z).1‖ < R ∧ ‖(P.move 0 a z).2‖ ≤ R

def domainSize (P : Density T) (L : ℝ) := L + (L+P.M*T)*(1+T) + 1

lemma domain_pos (P : Density T) (tn : 0 ≤ T) (ln : 0 ≤ L) : 0 < domainSize P L := by
  have := P.m_nonneg
  unfold domainSize
  positivity

lemma domain_speed (P : Density T) (tn : 0 ≤ T) (ln : 0 ≤ L) :
    L+P.M*T < domainSize P L := by
  have m := P.m_nonneg
  unfold domainSize
  linarith [mul_nonneg (add_nonneg ln (mul_nonneg m tn)) tn]

lemma motion_bound (P : Density T) (hz : ‖z‖ ≤ L) : motion P (domainSize P L) z := by
  intro a ha
  have n := ha.1.trans ha.2
  have m := P.m_nonneg
  have h₀ := left_mem_Icc.mpr n
  have ln := (norm_nonneg _).trans hz
  have u := (norm_snd_le _).trans hz
  have v := P.pos_dist h₀ h₀ ha u
  rw [P.move_self h₀,sub_zero,abs_of_nonneg ha.1,dist_eq_norm] at v
  refine ⟨?_,(P.speed h₀ ha u).trans (domain_speed P n ln).le⟩
  unfold domainSize
  have c := add_nonneg ln (mul_nonneg m n)
  linarith [norm_sub_norm_le (P.move 0 a z).1 z.1,(norm_fst_le _).trans hz,
    mul_le_mul_of_nonneg_left ha.2 c]

theorem landing_closed (P : Density T) (k : IsClosed K) (c : Continuous Z)
    (d p : ℝ) (z : PhasePoint) : IsClosed (landing P K Z d p z) := by
  let f (a : Launch × ℝ) := (site P z a.1.1).1
  have b : Continuous f := (Rank.site_cont P z).fst.comp continuous_fst.fst
  have v : IsClosed {a : Launch × ℝ | a.2 ∈ Icc 0 T ∧
      (a.2,a.1.2) ∈ close P K (f a) Z d p} := by
    unfold close
    simp only [ofPred_and]
    exact (isClosed_Icc.preimage continuous_snd).inter
      ((k.preimage (pre_cont P b continuous_fst.snd)).inter
        ((isClosed_le continuous_const (continuous_snd.sub b.fst).abs).inter
        (isClosed_le ((pos_cont P (b.prodMk continuous_snd) continuous_fst.snd).dist
          (c.comp continuous_snd)) continuous_const)))
  exact project isCompact_Icc v

theorem mass_eq (P : Density T) (k : IsClosed K) (bk : ∀ x ∈ K, ‖x‖ ≤ L)
    (ln : 0 ≤ L) (c : Continuous Z) (d p : ℝ) (z : PhasePoint) :
    mass P K Z d p z = (launches T (domainSize P L)).real (landing P K Z d p z) := by
  have m := (landing_closed P k c d p z).measurableSet
  obtain ⟨_,e⟩ := fibre_fubini (μ:=times T) (ν:=velocities (domainSize P L)) m
  rw [launches,e]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
  have h₀ := left_mem_Icc.mpr (ha.1.trans ha.2)
  let H := Prod.mk a ⁻¹' landing P K Z d p z
  have i : H ⊆ ball (0:R3) (domainSize P L) := by
    rintro v ⟨t,ht,_,g,_⟩
    let w := pre P (site P z a).1 v
    have b := P.speed h₀ ha ((norm_snd_le _).trans (bk w g))
    have eq : P.move 0 a w = ((P.move 0 a z).1,v) := P.inverse_move ha h₀ _
    rw [eq] at b
    exact mem_ball_zero_iff.mpr (b.trans_lt (domain_speed P (ha.1.trans ha.2) ln))
  change volume.real H = (volume.restrict (ball (0:R3) (domainSize P L))).real H
  rw [measureReal_def,measureReal_def,Measure.restrict_apply' measurableSet_ball,inter_eq_left.mpr i]

end Exceptional
end
end CoulombR12
