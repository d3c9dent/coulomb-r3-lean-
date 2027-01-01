import CoulombR12.DeletedGap.Exchange
import CoulombR12.CycleIntegral.Gain

/-! Finite cut into the large gaps, keeping the speed of the omitted edge in every region. -/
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

open CycleIntegral (pair cut_id raised scale_root orbits)

theorem cover (a : CycleTime.Ready c K Z p q J D C G)
    (b : Limit c q J x D C Y) (cp : 4 ≤ C)
    (eg : e ≠ g) (lo : ∀ t ∈ G, ∃ i j, i ≠ g ∧ j ≠ g ∧ count V^2*D ≤ |t i-t j|) :
    bill c K Z p q G ≤ ENNReal.ofReal (mult V Y (x g/x e^4)) := by
  have r : 1 ≤ count V := by linarith [CycleIntegral.card c]
  have large : D ≤ count V * D := le_mul_of_one_le_left a.dp.le r
  have nn := b.speeds
  have wp := (div_pos (nn.pos g) (pow_pos (nn.pos e) 4)).le
  let H := fun z : V × V => z.2 ≠ z.1 ∧ ¬touches c z.1 g
  let A := fun z : V × V => if H z then
    G ∩ (high c z.1 D ∩ high c z.2 D) else ∅
  have u : G ⊆ ⋃ z, A z := by
    intro t ht
    have d := lo t ht
    rw [sq,mul_assoc] at d
    obtain ⟨i,k,y⟩ := separated c t g (a.dp.trans_le large) d
    obtain ⟨j,n,q⟩ := CycleIntegral.pair c t i a.dp y
    have p := large.trans y
    refine mem_iUnion.mpr ⟨(i,j),?_⟩
    unfold A
    rw [ite_eq_left (show H (i,j) from ⟨n,k⟩)]
    exact ⟨ht,p,q⟩
  have quote (z : V × V) : bill c K Z p q (A z) ≤ ENNReal.ofReal (3*(Y*Real.sqrt (x g/x e^4))) := by
    unfold A
    split
    next e =>
      have l := a.sub (a.meas.inter ((high_m c z.1 D).inter (high_m c z.2 D))) inter_subset_left
      exact (payment c x nn e.1 e.2 eg).elim
        (apply_scheme l b cp e.1 (fun _ t => t.2.1) (fun _ t => t.2.2) wp)
        (apply_scheme l b cp e.1.symm (fun _ t => t.2.2) (fun _ t => t.2.1) wp)
    next => simp [bill,score]
  unfold bill score
  refine (lintegral_mono_set u).trans ((lintegral_iUnion_le _ _).trans
    ((tsum_le_tsum quote).trans_eq ?_))
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,nsmul_eq_mul,
    mult,count,← ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),Nat.cast_mul,pow_two]

/-- Lemma cycle:gain. The large gap may vary with the time vector.
In particular the multiplier edge need not touch it. -/
theorem gain (c : Circuit V) (h : Data F C D R D₁ B η K p q G n)
    (qp : 1 ≤ Q) (l : ∀ b, q b ≤ Q) (eg : e ≠ g)
    (gap : ∀ t ∈ G, ∃ i j, i ≠ g ∧ j ≠ g ∧ D ≤ |t i-t j|) :
    ENNReal.ofReal (q e ^ 2) * bill c K (orbits F (fun _ => 0)) p q G ≤
      ENNReal.ofReal (mult V (amount V Q D C (toll V C R n η)) 1 * Q^2 * Real.sqrt (q g)) := by
  have f := h.free c
  have b := limit f qp l (h.fee_pos c) (fun _ _ _ => (sq _).symm.le)
  have y := cover f b (raised c h.cp) eg (by rw [cut_id c];exact gap)
  refine (mul_le_mul' le_rfl y).trans ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let X := amount V Q D C (toll V C R n η)
  have xp : 0 < X := b.pos
  have z := scale_root (h.qp e) (h.qp g) qp
  unfold mult
  rw [Real.sqrt_one,mul_one]
  refine le_trans (b:=count V^2 * (3*X) * (q e^2 * Real.sqrt (q g/Q/(q e/Q)^4))) ?_
    ((mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (mul_assoc ..).symm)
  unfold shrink X amount
  exact le_of_eq (by ring)

end
end CoulombR12.DeletedGap
