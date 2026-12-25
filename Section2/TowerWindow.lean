import CoulombR3.Section2.TowerScale
open MeasureTheory Set Filter Function Metric
open scoped RealInnerProductSpace Topology Interval ContDiff
namespace CoulombR3.Section2.Background.Picard.Tower
open CoulombR3.Section1 ContinuousLinearMap
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {C D M : ℝ} {n : ℕ}

open Box
variable {R L T : ℝ} {p : PhasePoint → ℝ}
theorem window (a : Seed p R L) (hk : K R L*T ≤ 1/2)
    (ht : 0 ≤ T) (hp : J n 1 M p) :
    ∃ D C : ℝ, 1 ≤ D ∧ 1 ≤ C ∧ ∀ i t, t ∈ Icc 0 T → J n D C (iter a hk i t) := by
  let C := max L (max M (cost n 2 * L))
  have hl : L ≤ C := le_max_left ..
  have hc := a.l.trans hl
  have h0 := zero_le_one.trans hc
  have h1 : J n 1 C p := hp.mono (le_max_of_le_right (le_max_left ..)) zero_le_one
  obtain ⟨W,hw,hv⟩ := velocity n R C h0
  let δ := 1/(|cost n 2 * W|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have init (i : ℕ) : iter a hk i 0 = p := by
    cases i with
    | zero => rfl
    | succ i =>
      let h : Box R L T (iter a hk i) := (a.seq hk i).property
      have ho : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht⟩
      funext z
      change p (h.back 0 z) = p z
      rw [h.back_eq ho,(h.flow ho).initial ho]
  have step (m : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ i t, t ∈ Icc 0 T →
      t ≤ m*δ → J n D C (iter a hk i t) := by
    induction m with
    | zero =>
      refine ⟨1,le_rfl,?_⟩
      intro i t he h
      rw [le_antisymm (by simpa using h : t ≤ 0) he.1,init]
      exact h1
    | succ m ih =>
      obtain ⟨D,hd,old⟩ := ih
      have hn := zero_le_one.trans hd
      have hd' := one_le_mul_of_one_le_of_one_le hc hd
      have hy := zero_le_one.trans hd'
      refine ⟨C*D,hd',?_⟩
      let s := (m:ℝ)*δ
      have hs : 0 ≤ s := by unfold s; positivity
      intro i
      induction i with
      | zero => exact fun _ _ _ => h1.scale h0 zero_le_one hd'
      | succ i ih =>
        intro t he h
        by_cases e : t ≤ s
        · exact (old _ _ he e).scale h0 hn (le_mul_of_one_le_left hn hc)
        have hst := le_of_not_ge e
        have hS : s ∈ Icc 0 T := ⟨hs,hst.trans he.2⟩
        let d := t-s
        have hh : s+d = t := by unfold d; ring
        have hdt : d ∈ Icc 0 d := ⟨sub_nonneg.mpr hst,le_rfl⟩
        have ho : (0:ℝ) ∈ Icc 0 d := ⟨le_rfl,hdt.1⟩
        have hle : d ≤ δ := by rw [Nat.cast_succ] at h; unfold d s; linarith
        have hsmall : cost n 2 * W * d ≤ 1 := by
          have H := (le_div_iff₀ (by positivity : 0 < |cost n 2 * W|+1)).mp hle
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
            (le_add_of_nonneg_right zero_le_one)) hdt.1).trans H
        let b : Box R L T (iter a hk i) := (a.seq hk i).property
        let u := slide b hs (hh.le.trans he.2)
        have hv' := hv u hl hd' (fun r hr => ih (s+r)
          ⟨add_nonneg hs hr.1,((add_le_add_right hr.2 s).trans hh.le).trans he.2⟩
          (((add_le_add_right hr.2 s).trans hh.le).trans h))
        have hj := flow_good u hdt ((mul_le_mul_of_nonneg_left
          (show d ≤ T by linarith [he.2]) (kp R L).le).trans hk)
          hy (zero_le_one.trans hw) hsmall hv' 0 ho
        have hj' := reset (old (i+1) s hS le_rfl) hc hd a.l
          ((a.seq hk (i+1)).property.lip s hS)
        have eq : iter a hk (i+1) t = iter a hk (i+1) s ∘
            (fun z => (u.flow hdt).atPhase z 0) := by
          funext z
          change p (b.back t z) = p (b.back s ((u.flow hdt).atPhase z 0))
          have hb := back_slide b hs (hh.le.trans he.2) hdt z
          rw [u.back_eq hdt] at hb
          rw [← hh]
          exact congrArg p hb
        rw [eq]
        exact (hj.compose hj' hy (zero_le_one.trans a.l)).mono
          (le_max_of_le_right (le_max_right ..)) hy
  obtain ⟨m,hm⟩ := exists_nat_gt (T/δ)
  obtain ⟨D,hd,b⟩ := step m
  exact ⟨D,C,hd,hc,fun i t he => b i t he (he.2.trans ((div_lt_iff₀ hδ).mp hm).le)⟩
end
end CoulombR3.Section2.Background.Picard.Tower

