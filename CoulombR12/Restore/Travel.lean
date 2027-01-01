import CoulombR12.Restore.Field
import CoulombR3.Section3.RestoreTravelBound

/-! Gronwall on the retained side. The residual is only needed along the actual path, including its two endpoints. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Sync PinMoment Repeat
open Restoration (dx dv err edgeX dy dw distE single kick edge_eq swap one_cont kick_le kick_cont
  vc xc move move_pair Stays arc_response multiplier apart inflate)
variable {n : ℕ} {P Q : GroupSystem n} {T : Twin P Q} {B : VlasovBackground}
    {a M d Z D Y C v σ R L : ℝ} {k b : ℕ} {w : Coordinates.Range}
    {i₀ j₀ l : Fin n} {s t₀ u : ℝ} {e : Sym2 (Fin n)}

open Restoration (phase_nn err_c reach_time stepTime length edge_cross)
def residual (B : VlasovBackground) (P Q : GroupSystem n) (x : Fin n) (D : ℝ) :=
  ∀ s ∈ common P Q, ∀ t ∈ common P Q, ‖resid B P Q x s t‖ ≤ D
def rate (B : VlasovBackground) := 1+B.L0
lemma rate_nn (B : VlasovBackground) : 0 ≤ rate B := add_nonneg zero_le_one B.hL0
theorem transfer (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (p : 0 ≤ D) {x : Fin n} (h : residual B P Q x D)
    (hs : s ∈ common P Q) (ht : t₀ ∈ common P Q) :
    err P Q x t₀ ≤ Real.exp (rate B*|t₀-s|)*(err P Q x s + D) := by
  rw [mul_comm]
  refine rough_gronwall_unordered hs (rate_nn B) (add_nonneg (phase_nn ..) p)
    (err_c T x) ?_ t₀ ht
  intro u hu
  have arc := (uIoc_subset_uIcc (a:=s) (b:=u)).trans (uIcc_subset_Icc hs hu)
  have j := ((bg_cont T fit x).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have k := ((vc T x).norm.integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have v := ((err_c T x).integrableOn_compact (μ:=volume) isCompact_Icc).mono_set arc
  have y : (∫ r in Set.uIoc s u, ‖dv P Q x r‖) + (∫ r in Set.uIoc s u, ‖bg B P Q x r‖) ≤
      ∫ r in Set.uIoc s u, rate B * err P Q x r := by
    rw [← integral_add k j]
    apply setIntegral_mono_on (k.add j) (v.const_mul _) measurableSet_uIoc
    intro r _
    have l : ‖bg B P Q x r‖ ≤ B.L0*‖dx P Q x r‖ := B.hE_lip_global r _ _
    simp only [Pi.add_apply,err,rate]
    linarith only [l,norm_nonneg (dx P Q x r),mul_nonneg B.hL0 (norm_nonneg (dv P Q x r))]
  have m : ‖dx P Q x u-dx P Q x s‖ ≤ ∫ r in Set.uIoc s u, ‖dv P Q x r‖ := by
    rw [move T _ hs hu]
    exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have e := h s hs u hu
  unfold resid at e
  have b := (norm_le_norm_sub_add ..).trans (add_le_add e
    intervalIntegral.norm_integral_le_integral_norm_uIoc)
  unfold err at *
  linarith only [m,b,y,norm_le_norm_sub_add (dx P Q x u) (dx P Q x s),
    norm_le_norm_sub_add (dv P Q x u) (dv P Q x s)]
variable {s₀ u₀ : ℝ}

theorem travel (T : Twin P Q) (fit : duration P Q ≤ B.T)
    (p : 0 ≤ D)
    (a : s₀ ∈ common P Q) (t : u₀ ∈ common P Q)
    (v : ℕ → Fin n) (f m : ℕ → ℝ)
    (h : ∀ i ≤ k, residual B P Q (v i) D)
    (y : err P Q (v 0) s₀ ≤ Y)
    (fi : ∀ i < k, f i ∈ common P Q)
    (cross : ∀ i < k, distE P Q (v i) (v (i+1)) (f i) ≤ m i)
    (len : ∑ i ∈ Finset.range k, length s₀ f i ≤ M)
    (cost : ∑ i ∈ Finset.range k, m i ≤ C) :
    err P Q (v k) u₀ ≤ Real.exp (rate B*(M+1))* (2*((k:ℝ)+1)*D+C+Y) := by
  let z := fun i => err P Q (v i) (stepTime s₀ f i)
  have z₀ : 0 ≤ z 0 := phase_nn ..
  have y' : z 0 ≤ Y := y
  have b (i) (hi : i < k) : 0 ≤ m i :=
    le_trans (by unfold distE; positivity) (cross i hi)
  have p' := rate_nn B
  have q := gronwall_chain_bound p' p k z (length s₀ f) m z₀ (fun _ _ => abs_nonneg _) b
    (fun i hi => by
      have u := transfer T fit p (h i hi.le) (reach_time a fi hi.le) (fi i hi)
      have s : stepTime s₀ f (i+1) = f i := by simp [stepTime]
      unfold z
      rw [s]
      apply (edge_cross ..).trans
      apply add_le_add _ (cross i hi)
      apply u.trans
      exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
  have nn : 0 ≤ C := (Finset.sum_nonneg (fun i hi => b i (Finset.mem_range.mp hi))).trans cost
  have lg : 0 ≤ M := (Finset.sum_nonneg (fun i _ => abs_nonneg _)).trans len
  have cap := Real.one_le_exp (mul_nonneg p' lg)
  have ms := (Finset.sum_nonneg (s:=Finset.range k) (f:=m) (fun i hi => b i (Finset.mem_range.mp hi)))
  have q' : z k ≤ Real.exp (rate B*M)*(Y+2*(k:ℝ)*D+C) :=
    q.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left len p'))
      (add_le_add (add_le_add_left y' _) cost) (by positivity) (Real.exp_pos _).le)
  have last := reach_time a fi (le_refl k)
  refine (transfer T fit p (h k le_rfl) last t).trans ?_
  rw [mul_add (rate B),mul_one,Real.exp_add,mul_comm (Real.exp (rate B*M)),mul_assoc]
  apply mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right p'
    (apart (fit.trans B.hT_le_one) last t))) _ (add_nonneg (phase_nn ..) p) (Real.exp_pos _).le
  change z k + D ≤ _
  linarith only [q',mul_le_mul_of_nonneg_right cap p,p]

end
end CoulombR12.Restore
