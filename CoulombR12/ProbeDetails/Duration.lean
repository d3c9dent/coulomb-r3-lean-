import CoulombR12.ProbeDetails.Deterministic

/-! The duration estimate for each velocity band, with a separate singleton characteristic free to coincide with a probe. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.ProbeDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
set_option linter.unusedSectionVars false
variable {n k m K : ℕ} {B : VlasovBackground} {P : GroupSystem k}
    {R s t a b C D γ : ℝ} {i : Fin k} {X V Y U : ℝ → R3}
    {Ω : Type u} [MeasurableSpace Ω]

def band (s R Q : ℝ) (V U : ℝ → R3) :=
  Icc 0 s ∩ {t | Q/2 < probeB R V U t ∧ probeB R V U t ≤ Q}

theorem duration (B : VlasovBackground) (K : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 256 ≤ n → ∀ {R}, ProbeScaleOK n R →
      ∀ s ∈ Icc 0 B.T, ∀ {k} (P : GroupSystem k), Probe B n K R s P →
      ∀ i, ∀ Y U, Characteristic B s Y U →
      ∀ Q p : ℝ, 0 < Q → R/(2*Q) ≤ p →
        volume (band s R Q (P.v i) U ∩ {t | probeR (P.x i) Y t ≤ p}) ≤
          ENNReal.ofReal (C*p/Q) := by
  obtain ⟨A,e⟩ := proposition_1_1 (K+1) B.L0 1 0 (1/2) B.hL0 zero_le_one le_rfl (by norm_num)
  refine ⟨max 8 (2*(A:ℝ)),by positivity,?_⟩
  intro n ns R ok s st k P h i Y U char Q p qp rp
  obtain ⟨D,⟨hk,q⟩,x,v⟩ := realize h (by omega) ok st.2 i
  obtain ⟨e₁,e₂,e₃,_,_,e₆,_,e₈,_⟩ := q
  have j : D.J = Icc 0 s := by rw [GroupSystem.J,D.ht₀,e₂]
  let S := D.appendCharacteristic B.E (fun i t _ => e₈ i t)
    (by rw [e₃]; exact B.hE_lip_global) Y U (by rw [j]; exact char.yc)
    (by rw [j]; exact char.uc) (by rw [j]; exact char.position)
    (by rw [j]; exact char.velocity) (by rw [j]; exact acceleration char st.2)
  have extX : S.x i.castSucc = D.x i := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
  have extV : S.v i.castSucc = D.v i := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
  have y : S.x (Fin.last k) = Y := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
  have u : S.v (Fin.last k) = U := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
  have g : ∀ l, ∀ t ∈ S.J, ‖S.g l t‖ ≤ 1*S.N^(-(1/3:ℝ)) := by
    intro l t ht
    refine Fin.lastCases ?_ ?_ l
    · have a : S.g (Fin.last k) t = 0 := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
      rw [a,norm_zero,one_mul]
      exact Real.rpow_nonneg S.hN.le _
    intro m
    have a : S.g m.castSucc t = D.g m t := by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
    rw [a]
    have l := D.hg_bound m t ht
    rw [e₆] at l
    exact l
  have rem : ∀ l t, S.B l t = 0 := by
    intro l t
    refine Fin.lastCases ?_ ?_ l
    · simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton]
    intro m
    simpa only [D.hB_zero] using
      (show S.B m.castSucc t = D.B m t by simp [S,TestGroup.appendCharacteristic,GroupSystem.appendSingleton])
  obtain ⟨a,b,c,d⟩ := scale ns ok
  have l := probe_shell_duration K B.L0 1 B.hL0 zero_le_one A e hk D i e₃ e₆ a b
    (by rw [e₁]; exact c) (by rw [e₁]; exact d) Y U S D.len_le_one rfl e₃
    extX y extV u g rem qp rp
  rw [show S.J = Icc 0 s from j,x,v] at l
  exact l

end
end CoulombR12.ProbeDetails
