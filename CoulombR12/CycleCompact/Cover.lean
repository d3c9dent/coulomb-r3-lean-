import CoulombR12.CycleCompact.Two

/-! Summing over the choices of long lags and the two short-separated dates. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleCompact
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace CycleBox Returns CycleLocal CycleLong CycleTime CycleSum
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
open CycleSpeed
variable {s₀ w₀ : ℝ} {j₁ j₂ : V}

open CycleIntegral (count big_pair mult cut inflate amount cut_id raised)

lemma cover (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C) (n : 4 ≤ Fintype.card V)
    (h : ∀ t ∈ G, ∃ i j, count V^2*D ≤ |t i-t j|)
    (d : v ≠ w) (ps : 0 < s) (ss : s ≤ 1)
    (extra : ∀ t ∈ G, |t v-t w| ≤ C*(s^3*D)) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y 1) * ENNReal.ofReal s := by
  let A := fun z : V × V => if z.2 ≠ z.1 then
    G ∩ (high c z.1 D ∩ high c z.2 D) else ∅
  have u : G ⊆ ⋃ z, A z := by
    intro t ht
    obtain ⟨i,j,r,p,q⟩ := big_pair c t a.dp (h t ht)
    refine mem_iUnion.mpr ⟨(i,j),?_⟩
    unfold A
    rw [ite_eq_left r]
    exact ⟨ht,p,q⟩
  have r (z : V × V) : bill c K Z p q (A z) ≤ ENNReal.ofReal (3*(Y*s)) := by
    unfold A
    split
    next e =>
      have l := a.sub (a.meas.inter ((high_m c z.1 D).inter (high_m c z.2 D))) inter_subset_left
      exact two l b cp n e (fun _ t => t.2.1) (fun _ t => t.2.2) d ps ss
        (fun t g => extra t g.1)
    next => simp [bill,score]
  unfold bill score
  refine (lintegral_mono_set u).trans ((lintegral_iUnion_le _ _).trans
    ((tsum_le_tsum r).trans_eq ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,
    mult,count,← ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_mul,
    pow_two,Real.sqrt_one,mul_one,←ENNReal.ofReal_mul' ps.le]
  simp only [mul_assoc]

def near (L : ℝ) (t : V → ℝ) := ∃ i j, i ≠ j ∧ |t i - t j| ≤ L

def stripe (L : ℝ) (i j : V) := {t : V → ℝ | i ≠ j ∧ |t i-t j| ≤ L}

lemma stripe_m (L : ℝ) (i j : V) : MeasurableSet (stripe L i j) :=
  (MeasurableSet.const _).inter
    (measurableSet_le (((measurable_pi_apply i).sub (measurable_pi_apply j)).abs) measurable_const)

lemma near_m (V : Type) [Fintype V] (L : ℝ) : MeasurableSet {t : V → ℝ | near L t} := by
  rw [show {t : V → ℝ | near L t} = ⋃ i, ⋃ j, stripe L i j by ext; simp [stripe,near]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => stripe_m L i j

lemma any (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C) (n : 4 ≤ Fintype.card V)
    (h : ∀ t ∈ G, ∃ i j, count V^2*D ≤ |t i-t j|)
    (ps : 0 < s) (ss : s ≤ 1) (extra : ∀ t ∈ G, near (C*(s^3*D)) t) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y 1) * ENNReal.ofReal (count V^2*s) := by
  let A := fun z : V × V => G ∩ stripe (C*(s^3*D)) z.1 z.2
  have u : G ⊆ ⋃ z, A z := by
    intro t ht
    obtain ⟨i,j,d,k⟩ := extra t ht
    exact mem_iUnion.mpr ⟨(i,j),ht,d,k⟩
  have r (z : V × V) :
      bill c K Z p q (A z) ≤ ENNReal.ofReal (mult V Y 1) * ENNReal.ofReal s := by
    rcases (A z).eq_empty_or_nonempty with e|⟨t,g⟩
    · simp [e,bill,score]
    exact cover (a.sub (a.meas.inter (stripe_m _ _ _)) inter_subset_left) b cp n
      (fun t m => h t m.1) g.2.1 ps ss (fun _ m => m.2.2)
  unfold bill score
  refine (lintegral_mono_set u).trans ((lintegral_iUnion_le _ _).trans
    ((tsum_le_tsum r).trans_eq ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,
    count,← ENNReal.ofReal_natCast,Nat.cast_mul,pow_two,ENNReal.ofReal_mul' ps.le,
    mul_left_comm]

end
end CoulombR12.CycleCompact
