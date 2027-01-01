import CoulombR12.SupportDetails.Events

/-! A fixed threshold puts both outgoing preimages in the same support neighbourhood. The incoming pair may have zero relative velocity. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SupportDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open ElasticRank (pack)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {K : Set PhasePoint} {A : Seed}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

theorem distance {u u' : R3} (h : scattering v w u u') :
    dist u v ≤ ‖v-w‖ ∧ dist u' v ≤ ‖v-w‖ := by
  have zero : u+u'-(v+w) = 0 := sub_eq_zero.mpr h.1.symm
  have l := norm_sub_le (u-u') (v-w)
  have r := norm_add_le (u-u') (v-w)
  have right : (u-u')+(v-w) = (2:ℝ) • (v-u') := by
    rw [← add_zero ((2:ℝ) • (v-u')),←zero];module
  have left : (u-u')-(v-w) = (2:ℝ) • (u-v) := by
    rw [← add_zero ((u-u')-(v-w)),←zero];module
  rw [left,norm_smul,Real.norm_of_nonneg (by norm_num),←h.2] at l
  rw [right,norm_smul,Real.norm_of_nonneg (by norm_num),←h.2] at r
  rw [dist_comm u',dist_eq_norm,dist_eq_norm]
  constructor <;> linarith

theorem slow (e : P.f = Q.f) {r : ℝ} (rp : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Icc 0 T, ∀ x v w u u' : R3,
      inTube Q (r/2) a x v → scattering v w u u' → ‖v-w‖ ≤ δ →
      inTube Q r a x u ∧ inTube Q r a x u' := by
  let C := Real.exp (max 1 P.M*T)
  have cp : 0 < C := Real.exp_pos _
  refine ⟨r/2/C,by positivity,?_⟩
  intro a ha x v w u u' hv h low
  obtain ⟨y,hy,close⟩ := hv
  have z := left_mem_Icc.mpr (ha.1.trans ha.2)
  have k : LipschitzWith ⟨C,cp.le⟩ (phase Q a 0) := by
    rw [phase_eq Q P e ha z];exact P.move_lipschitz ha z
  have near (s : R3) (b : dist s v ≤ ‖v-w‖) : inTube Q r a x s := by
    refine ⟨y,hy,(dist_triangle _ (phase Q a 0 (x,v)) _).trans ?_⟩
    have f : dist (phase Q a 0 (x,s)) (phase Q a 0 (x,v)) ≤ C * dist s v := by
      have h₁ : dist ((x,s) : PhasePoint) (x,v) = dist s v := by
        rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
      exact (k.dist_le_mul (x,s) (x,v)).trans_eq (by rw [h₁];rfl)
    have l := (le_div_iff₀ cp).mp (b.trans low)
    linarith only [close,f,l]
  exact ⟨near u (distance h).1,near u' (distance h).2⟩

end
end CoulombR12.SupportDetails
