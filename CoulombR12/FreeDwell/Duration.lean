import CoulombR12.FreeDwell.Normalize

/-! Dwell time at distance p for a relative free flight on the full signed interval, including the initial shear. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.FreeDwell
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast gain gp travel_bound)
open ShortFlow (path slope path_eq)
open OneKernel (Track)
attribute [local irreducible] Returns.Force.go Density.move
variable {a T s t l r d p q u v C E D L R K : ℝ} {F : FlowData a T}
  {x y z w : PhasePoint} {I : Set ℝ}

def width (F : FlowData a T) := F.M*coeff F*(T- -a)

lemma width_nn (F : FlowData a T) : 0 ≤ width F :=
  mul_nonneg (mul_nonneg F.pos (pos F).le) (sub_nonneg.mpr (ab F))

theorem normalized (hs : s ∈ Icc (-a) T) (dp : 0 < size F s x y) :
    Track (-a) T (width F) (normal F (size F s x y) x y) := by
  have g := (ShortFlow.short F x y).1
  have c : Continuous (fun t => path F x y (projIcc (-a) T (ab F) t)) :=
    g.domRestrict.comp continuous_projIcc
  refine ⟨width_nn F,(continuous_const (y:=(size F s x y)⁻¹)).smul c,
    fun _ l _ r => position _ l r,fun t => F.M * coeff F * (t- -a),?_⟩
  intro l hl
  have cp : 0 ≤ F.M * coeff F := mul_nonneg F.pos (pos F).le
  refine ⟨⟨mul_nonneg cp (sub_nonneg.mpr hl.1),mul_le_mul_of_nonneg_left
    (show l- -a ≤ T- -a by linarith [hl.2]) cp⟩,?_⟩
  intro r hr ord
  exact (velocity hs hl hr dp ord).trans_eq (by ring)

lemma zero : Track (-a) T 0 (fun _ => 0) := by
  refine ⟨le_rfl,continuous_const,?_,fun _ => 0,?_⟩ <;> simp

def duration (F : FlowData a T) :=
  Fork.dwell (width F) / ((coeff F)⁻¹)^2 + (T- -a)*coeff F

lemma dwell_pos (F : FlowData a T) : 0 < Fork.dwell (width F) := by
  unfold Fork.dwell
  positivity [width_nn F]

lemma duration_pos (F : FlowData a T) : 0 < duration F :=
  add_pos_of_pos_of_nonneg (div_pos (dwell_pos F) (by positivity [pos F]))
    (mul_nonneg (sub_nonneg.mpr (ab F)) (pos F).le)

lemma away (hs : s ∈ Icc (-a) T) (ht : t ∈ Icc (-a) T)
    (near : ‖(coast F t x-coast F t y).1‖ ≤ p)
    (far : coeff F*p < size F s x y) (dp : 0 < size F s x y) :
    ‖(normal F (size F s x y) x y t).1‖ ≤ p / size F s x y ∧
    (coeff F)⁻¹ ≤ ‖(normal F (size F s x y) x y t).2‖ := by
  rw [normal_at ht,Prod.smul_fst,Prod.smul_snd,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr dp)]
  refine ⟨by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left near (by positivity),?_⟩
  rw [le_inv_mul_iff₀ dp,←div_eq_mul_inv,div_le_iff₀ (pos F),mul_comm _ (coeff F)]
  have u := transfer (x:=x) (y:=y) ht hs (F:=F)
  unfold size at u
  rw [Prod.norm_def,Prod.norm_def,mul_max_of_nonneg _ _ (pos F).le] at u
  exact (le_max_iff.mp u).resolve_left (not_le_of_gt
    ((mul_le_mul_of_nonneg_left near (pos F).le).trans_lt far))

lemma visit (hs : s ∈ Icc (-a) T) (dp : 0 < size F s x y) (pn : 0 ≤ p)
    (hit : ∀ t ∈ I, t ∈ Icc (-a) T ∧ ‖(coast F t x-coast F t y).1‖ ≤ p) :
    volume I ≤ ENNReal.ofReal (duration F * p / size F s x y) := by
  have c := pos F
  have w := dwell_pos F
  have g := sub_nonneg.mpr (ab F)
  have tail : 0 ≤ (T- -a)*coeff F := by positivity
  have head : 0 ≤ Fork.dwell (width F) / ((coeff F)⁻¹)^2 := by positivity
  rcases lt_or_ge (coeff F*p) (size F s x y) with far|close
  · have u : ∀ t ∈ I, t ∈ Icc (-a) T ∧
        ‖(normal F (size F s x y) x y t).1 - ((0:PhasePoint).1)‖ ≤ p/size F s x y ∧
        (coeff F)⁻¹ ≤ ‖(normal F (size F s x y) x y t).2 - ((0:PhasePoint).2)‖ := by
      intro t ht
      simpa using And.intro (hit t ht).1 (away hs (hit t ht).1 (hit t ht).2 far dp)
    refine ((normalized hs dp).duration zero u (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one F))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [add_zero,duration,add_mul,add_div]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
    ring
  · refine ((measure_mono (show I ⊆ Icc (-a) T from
      fun t ht => (hit t ht).1)).trans_eq Real.volume_Icc).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ dp,duration,add_mul]
    exact le_add_of_nonneg_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left close g).trans_eq (by ring))

end
end CoulombR12.FreeDwell
