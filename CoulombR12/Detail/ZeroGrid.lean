import CoulombR3.Section1.NetClosed

/-! A net at time zero. Adapted from ATG Section1.NetClosed.zero_all with mesh size independent of the particle scale and the bound on g. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.Detail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

theorem zero_grid {k : ℕ} (E : ℝ → R3 → R3) (L₀ C₀ Emax : ℝ) (hc : 0 < C₀) {X r N b : ℝ}
    (hN : 1 ≤ X) (hb₀ : X⁻¹ ≤ r) :
    ∃ (M : ℕ) (reps : Fin M → TestGroup k),
      (M : ℝ) ≤ (2:ℝ)^(k*k) * ((2 * C₀ + 3) * X) ^ (6 * k) ∧
      (∀ r, IsNetGroup E L₀ C₀ Emax b N 0 (reps r).cls (reps r)) ∧
      ∀ TG, IsNetGroup E L₀ C₀ Emax b N 0 TG.cls TG →
        ∃ j, (∀ i l, (reps j).cls i = (reps j).cls l ↔ TG.cls i = TG.cls l) ∧ (∀ i, ‖TG.x i 0 - (reps j).x i 0‖ ≤ 3 * r) ∧
          (∀ i, ‖TG.v i 0 - (reps j).v i 0‖ ≤ 3 * r) := by
  classical
  have hNpos : 0 < X := by linarith
  have hb : 0 < r := lt_of_lt_of_le (inv_pos.mpr hNpos) hb₀
  obtain ⟨T, hTcard, hTcov⟩ := exists_boxCell_finset (D := C₀) hb (by linarith [hc])
    (fun _ : Fin k × Fin 3 => (0 : ℝ))
  let Good := fun TG : TestGroup k =>
    IsNetGroup E L₀ C₀ Emax b N 0 TG.cls TG
  let code := fun TG : TestGroup k => (posGrid r (fun i => TG.x i 0), velGrid r (fun i => TG.v i 0))
  let part := fun TG : TestGroup k => fun ij : Fin k × Fin k => decide (TG.cls ij.1 = TG.cls ij.2)
  let full := fun TG => (part TG,code TG)
  let U := (Finset.univ : Finset (Fin k × Fin k → Bool))
  let codes := (U ×ˢ (T ×ˢ T)).filter (fun c => ∃ TG, Good TG ∧ full TG = c)
  let pick : codes → TestGroup k := fun c => Classical.choose (Finset.mem_filter.mp c.2).2
  have hpick (c : codes) : Good (pick c) ∧ full (pick c) = c.1 :=
    Classical.choose_spec (Finset.mem_filter.mp c.2).2
  let e : codes ≃ Fin codes.card := codes.equivFin
  refine ⟨codes.card, fun r => pick (e.symm r), ?_, fun r => (hpick (e.symm r)).1, ?_⟩
  · have hTcard' : (T.card : ℝ) ≤ ((2 * C₀ + 3) * X) ^ (3 * k) := by
      have hn : ((⌊2 * C₀ / r⌋₊ + 3 : ℕ) : ℝ) ≤ (2 * C₀ + 3) * X := by
        have hC : 0 ≤ C₀ := by linarith [hc]
        have hbN : 1 / r ≤ X := by
          simpa only [one_div, inv_inv] using inv_anti₀ (inv_pos.mpr hNpos) hb₀
        have hscale : 2 * C₀ / r ≤ 2 * C₀ * X := by
          rw [show 2 * C₀ / r = (2 * C₀) * (1 / r) by ring]
          exact mul_le_mul_of_nonneg_left hbN (by positivity)
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * C₀ / r by positivity)]
      have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((⌊2 * C₀ / r⌋₊ + 3 : ℕ) : ℝ))
        hn (Fintype.card (Fin k × Fin 3))
      have hcast : (T.card : ℝ) ≤ (((⌊2 * C₀ / r⌋₊ + 3 : ℕ) : ℝ)) ^
          Fintype.card (Fin k × Fin 3) := by exact_mod_cast hTcard
      simpa [Fintype.card_prod, Nat.mul_comm] using hcast.trans h
    have hcodes : codes.card ≤ U.card * (T.card * T.card) := by
      simpa [codes, Finset.card_product] using Finset.card_filter_le (U ×ˢ (T ×ˢ T))
        (fun c => ∃ TG, Good TG ∧ full TG = c)
    have hmul := mul_le_mul hTcard' hTcard' (by positivity)
      (pow_nonneg (by nlinarith [hc]) _)
    have hu : U.card = 2^(k*k) := by simp [U]
    rw [hu] at hcodes
    refine (by exact_mod_cast hcodes : (codes.card : ℝ) ≤ 2^(k*k)*((T.card : ℝ)*T.card)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [← pow_add, show 3 * k + 3 * k = 6 * k by omega] using hmul
  · intro TG hTG
    have hC : TG.C₀ = C₀ := hTG.2.2.2.1
    have hx (i : Fin k) : ‖TG.x i 0‖ ≤ C₀ := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.v i 0)]
    have hv (i : Fin k) : ‖TG.v i 0‖ ≤ C₀ := by
      have h := TG.hinit_xv i
      rw [hC] at h
      linarith [norm_nonneg (TG.x i 0)]
    have hcod : full TG ∈ codes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ⟨TG, hTG, rfl⟩⟩
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.x q.1 0) q.2).trans (hx q.1)
      · exact hTcov _ fun q => by simpa using (abs_coord_le_norm (TG.v q.1 0) q.2).trans (hv q.1)
    let c : codes := ⟨full TG, hcod⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    have hcodesEq : code TG = code (pick c) := congrArg Prod.snd (hpick c).2.symm
    refine ⟨e c, ?_, ?_, ?_⟩
    · intro i j
      dsimp only
      rw [hec]
      have he : part (pick c) = part TG := congrArg Prod.fst (hpick c).2
      simpa [part] using congrFun he (i,j)
    · intro i
      dsimp only
      rw [hec]
      have hpos : posGrid r (fun l => TG.x l 0) = posGrid r (fun l => (pick c).x l 0) :=
        congrArg Prod.fst hcodesEq
      exact norm_sub_le_of_posGrid_eq hb hpos i
    · intro i
      dsimp only
      rw [hec]
      have hvel : velGrid r (fun l => TG.v l 0) = velGrid r (fun l => (pick c).v l 0) :=
        congrArg Prod.snd hcodesEq
      exact norm_sub_le_of_velGrid_eq hb hvel i

end
end CoulombR12.Detail
