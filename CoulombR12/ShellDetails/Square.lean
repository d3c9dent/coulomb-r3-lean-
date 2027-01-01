import CoulombR12.ShellDetails.Cauchy

/-! The full weighted second-moment chain on every measurable window, for every admissible probe and every characteristic. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ShellDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open ProbeDetails ConcentrationDetails
open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ δ : ℝ} {i : Fin k} {X V : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]
variable {J : Set ℝ} {Y U : ℝ → R3}

theorem convert_sq (e : Regular s R J X V Y U) {k : ℕ} (cp : 0 < C)
    (h : let I := fun ν : ℕ => ∫⁻ t in part s R J X V Y U k,
          ENNReal.ofReal ((probeR X Y t ^ ν)⁻¹)
         (I 2)^2 ≤ ENNReal.ofReal (8*C/probeShellQ k)*I 3) :
    probeRawIntegral X Y (part s R J X V Y U k) 2 ^ 2 / probeShellQ k ≤
      (8*C) * (probeRawIntegral X Y (part s R J X V Y U k) 3 / probeShellQ k ^ 2) := by
  let H := part s R J X V Y U k
  let I := fun ν => probeRawIntegral X Y H ν
  have q := probeShellQ_pos k
  have a (m : ℕ) : ∀ t, 0 ≤ (probeR X Y t ^ m)⁻¹ :=
    fun t => inv_nonneg.mpr (pow_nonneg (probeR_nonneg X Y t) _)
  have u (m : ℕ) : 0 ≤ I m := integral_nonneg (a m)
  have z (m : ℕ) : ENNReal.ofReal (I m) =
      ∫⁻ t in H, ENNReal.ofReal ((probeR X Y t ^ m)⁻¹) :=
    ofReal_integral_eq_lintegral_ofReal ((raw_int e.x e.v e.y e.u e.rp m).mono_set
      ((sub k).trans inter_subset_right)) (Eventually.of_forall (a m))
  dsimp only at h
  rw [←z 2,←z 3,←ENNReal.ofReal_pow (u 2),←ENNReal.ofReal_mul (by positivity)] at h
  have l := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (u 3))).mp h
  change I 2 ^ 2 / probeShellQ k ≤ 8*C * (I 3 / probeShellQ k ^ 2)
  refine (div_le_div_of_nonneg_right l q.le).trans_eq ?_
  ring

theorem square (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 256 ≤ n → ∀ {R}, ProbeScaleOK n R →
      ∀ s ∈ Icc 0 B.T, ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i, ∀ Y U, Characteristic B s Y U → ∀ J : Set ℝ, MeasurableSet J →
      let A := fun H m => probeRawIntegral (P.x i) Y H m
      let H := window s R J (P.x i) (P.v i) Y U
      let Q := part s R J (P.x i) (P.v i) Y U
      let L := ∑ k ∈ indices R, A (Q k) 2 ^ 2 / probeShellQ k
      let M := ∑ k ∈ indices R, A (Q k) 3 / probeShellQ k ^ 2
      let W := ∫ t in H, weighted R (P.x i) (P.v i) Y U t
      (A H 2)^2 ≤ 2*L ∧ L ≤ 8*C*M ∧ M ≤ W ∧ (A H 2)^2 ≤ 16*C*W := by
  obtain ⟨C,cp,o⟩ := occupation B K
  refine ⟨C,cp,?_⟩
  intro n ns R ok s st k P h i Y U z J mj A H Q L M W
  have x := P.hx_cont i
  have v := P.hv_cont i
  rw [h.start,h.finish] at x v
  have e : Regular s R J (P.x i) (P.v i) Y U :=
    ⟨ok.1,(scale ns ok).2.1,mj,x,v,z.yc,z.uc⟩
  have l : L ≤ 8*C*M := by
    dsimp only [L,M]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => convert_sq e cp
      (o ns ok s st P h i Y U z _ (probeShellQ_pos k) J mj).2.2
  refine ⟨schwarz e,l,compare e,?_⟩
  have u : L ≤ 8*C*W := l.trans (mul_le_mul_of_nonneg_left (compare e) (by positivity))
  exact (schwarz e).trans ((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

end
end CoulombR12.ShellDetails
