import CoulombR12.CycleIntegral.Gaps

/-! Sum over all choices of the two large gaps, optionally with one specified in advance. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleIntegral
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum CycleSpeed
open CoulombR3.Section2.Background
set_option linter.unusedSectionVars false
attribute [local irreducible] Force.go Density.move
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V} {i j : V}
  {p q r u s t d a T C R : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F : FlowData a T} {P : Density T} {H : Force T}
open Returns.Chart (Twin Dates gap record record_of_hit record_meas record_finite)
variable {D B η κ : ℝ} {W : Weights} {ν : Measure PhasePoint} {n : ℕ} {z : Twin}
variable {l h b w f v : V} {m J A L D₁ δ : ℝ}
variable {Z : V → Motion} {p q J : V → ℝ} {G E : Set (V → ℝ)} {k : V}
  {Y M x₀ y₀ : ℝ}
variable {x : V → ℝ} {e g b₁ b₂ b₃ b₄ : V} {U W₁ Q : ℝ}

def mult (V : Type) [Fintype V] (Y W : ℝ) := count V^2 * (3*(Y*Real.sqrt W))

theorem cover (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C)
    (h : ∀ t ∈ G, ∃ i j, j ≠ i ∧ D ≤ Lag.gap c t i ∧ D ≤ Lag.gap c t j ∧ goal c x i j W₁) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y W₁) := by
  let H := fun z : V × V => z.2 ≠ z.1 ∧ goal c x z.1 z.2 W₁
  let A := fun z : V × V => if H z then
    G ∩ (high c z.1 D ∩ high c z.2 D) else ∅
  have u : G ⊆ ⋃ z, A z := by
    intro t ht
    obtain ⟨i,j,n,p,q,k⟩ := h _ ht
    refine mem_iUnion.mpr ⟨(i,j),?_⟩
    unfold A
    rw [ite_eq_left (show H (i,j) from ⟨n,k⟩)]
    exact ⟨ht,p,q⟩
  have r (z : V × V) : bill c K Z p q (A z) ≤ ENNReal.ofReal (3*(Y*Real.sqrt W₁)) := by
    unfold A
    split
    next e =>
      have l := a.sub (a.meas.inter ((high_m c z.1 D).inter (high_m c z.2 D))) inter_subset_left
      exact CycleSpeed.two l b cp e.1 (fun _ t => t.2.1) (fun _ t => t.2.2) e.2
    next => simp [bill,score]
  unfold bill score
  refine (lintegral_mono_set u).trans ((lintegral_iUnion_le _ _).trans
    ((tsum_le_tsum r).trans_eq ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,
    mult,count,← ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_mul,pow_two]

theorem basic (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C)
    (h : ∀ t ∈ G, ∃ i j, count V^2*D ≤ |t i-t j|) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y 1) := by
  apply cover a b cp
  intro t ht
  obtain ⟨i,j,e,l,r⟩ := big_pair c t a.dp (h t ht)
  exact ⟨i,j,e,l,r,simple c b.speeds _ _⟩

theorem prescribed (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C) (ei : touches c i e) (gi : ¬touches c i g)
    (h : ∀ t ∈ G, count V*D ≤ Lag.gap c t i) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y (x g/x e^4)) := by
  apply cover a b cp
  intro t ht
  obtain ⟨j,n,r⟩ := pair c t i a.dp (h t ht)
  exact ⟨i,j,n,(le_mul_of_one_le_left a.dp.le (by linarith [card c])).trans (h t ht),r,
    CycleSpeed.gain c b.speeds j g e ei gi⟩

end
end CoulombR12.CycleIntegral
