import CoulombR12.CycleCompact.Gross

/-! If the undeleted dates have positive diameter, a large consecutive gap misses the deleted index. -/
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

lemma step (c : Circuit V) (t : V → ℝ) (g : V) (dp : 0 < D)
    (no : ∀ i, ¬touches c i g → Lag.gap c t i < D) :
    ∀ s r : ℕ, 0 < r → r ≤ s → s < Fintype.card V →
      |t (c.pred^[s] g)-t (c.pred^[r] g)| ≤ (s:ℝ)*D := by
  intro s
  induction s with
  | zero => intro r a b; omega
  | succ s ih =>
    intro r a b l
    rcases b.eq_or_lt with he|lt
    · subst r;rw [sub_self,abs_zero];positivity
    have l' : s < Fintype.card V := by omega
    have big : 0 < s := by omega
    have hs := no (c.pred^[s+1] g) (by
      rintro (e|e)
      · exact c.no_return g (by omega) l e.symm
      rw [iterate_succ_apply',c.after_before] at e
      exact c.no_return g big l' e.symm)
    rw [gap,iterate_succ_apply',c.after_before,abs_sub_comm] at hs
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ D,iterate_succ_apply']
    exact (abs_sub_le _ (t (c.pred^[s] g)) _).trans
      (add_le_add hs.le (ih r a (by omega) l'))

lemma separated (c : Circuit V) (t : V → ℝ) (g : V) (dp : 0 < D)
    (h : ∃ i j, i ≠ g ∧ j ≠ g ∧ count V*D ≤ |t i-t j|) :
    ∃ i, ¬touches c i g ∧ D ≤ Lag.gap c t i := by
  obtain ⟨i,j,ig,jg,l⟩ := h
  obtain ⟨m,lm,rfl⟩ := c.reach g i
  obtain ⟨k,lk,rfl⟩ := c.reach g j
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => ig (by simp [e]))
  have kp : 0 < k := Nat.pos_of_ne_zero (fun e => jg (by simp [e]))
  by_contra! no
  have hs := step c t g dp no
  unfold count at l
  rcases le_total m k with le|le
  · rw [abs_sub_comm] at l
    exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr lk) dp).not_ge (l.trans (hs k m mp le lk))
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr lm) dp).not_ge (l.trans (hs m k kp le lm))

lemma four (c : Circuit V) (ii : ¬touches c i g) (jj : ¬touches c i e) (d : e ≠ g) :
    4 ≤ Fintype.card V := by
  have a : g ≠ i := fun h => ii (.inl h)
  have b : g ≠ c.after i := fun h => ii (.inr h)
  have u : e ≠ i := fun h => jj (.inl h)
  have v : e ≠ c.after i := fun h => jj (.inr h)
  have r := Finset.card_le_univ ({e,g,i,c.after i} : Finset V)
  simpa [d,a,b,u,v,(c.after_ne i).symm] using r

end
end CoulombR12.DeletedGap
