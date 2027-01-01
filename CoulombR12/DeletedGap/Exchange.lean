import CoulombR12.DeletedGap.Slice

/-! When at least four edges remain on the original circuit the third gap has a distinct fourth speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.DeletedGap
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
open CycleIntegral (Data mult count cut inflate amount toll)
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {r u s t d a T C R : ℝ} {K : Set PhasePoint} {F : FlowData a T}
  {D B η D₁ δ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ}
  {l h b w f v k e g b₁ b₂ b₃ b₄ : V} {Z : V → Motion} {p q J x : V → ℝ}
  {G E : Set (V → ℝ)} {Y M U W₁ Q : ℝ}

lemma exchange (a : Fork c i j k v b₁ b₂ b₃) (u : UnitSpeeds x)
    (d : b₂ ≠ b₃) (l : prod x ≤ W₁*x v) : scheme c x i j W₁ := by
  have pv := u.pos v
  have pa := u.pos b₁
  have pb := u.pos b₂
  have ph := u.pos b₃
  have m := u.quad a.ab a.av a.bv a.ah d a.vh
  have wp := pos_of_mul_pos_left (u.pos_prod.trans_le l) pv.le
  have h : ratio c x i j * (x v/x b₃)^2 ≤ W₁ := by
    have p := u.pos_prod
    rw [ratio,a.first,a.second,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = prod x * prod x^3 * (x v/x b₃)^2 := by rw [← pow_succ']
      _ ≤ (W₁*x v)*(x b₁*x b₂*x v*x b₃)^3*(x v/x b₃)^2 := by gcongr
      _ = W₁*(x b₁*x v*(x b₂*x v))^3*x b₃ := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (u.low _)
  exact Or.inr ⟨k,x v/x b₃,a.ki,a.kj,by positivity,h,
    (a.exchange u).trans_le (mul_le_mul_of_nonneg_left h (by positivity))⟩

lemma payment (c : Circuit V) (x : V → ℝ) (u : UnitSpeeds x)
    (ne : j ≠ i) (ng : ¬touches c i g) (eg : e ≠ g) :
    scheme c x i j (x g/x e^4) ∨ scheme c x j i (x g/x e^4) := by
  by_cases he : touches c i e
  · exact arrange u ne (CycleSpeed.gain c u j g e he ng)
  have n := four c ng he eg
  have p := u.pos e
  have l := u.low e
  have w := le_div_self (u.pos g).le (pow_pos p 4) (pow_le_one₀ p.le l)
  have m (v : V) (h : touches c i v) : prod x ≤ x g/x e^4*x v := by
    have d : g ≠ v := fun f => ng (f.symm ▸ h)
    have f : prod x ≤ x g*x v := by simpa [d] using u.sub {g,v}
    exact f.trans (mul_le_mul_of_nonneg_right w (u.pos _).le)
  by_cases b : j = c.after i
  · subst j
    exact Or.inl (exchange (left c i) u (CycleCompact.sep c n i).symm (m _ (.inr rfl)))
  by_cases z : i = c.after j
  · subst i
    exact Or.inr (exchange (left c j) u (CycleCompact.sep c n j).symm (m _ (.inl rfl)))
  exact Or.inl (Or.inl ((CycleCompact.disjoint c u ne.symm z (Ne.symm b) g).trans w))

end
end CoulombR12.DeletedGap
