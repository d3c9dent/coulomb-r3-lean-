import CoulombR12.CycleBox.Smooth

/-! Lower and upper estimates on the overlap of two observations. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleBox
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag CycleTrace
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {p q r u s t d a T : ℝ} {x y : PhasePoint} {K : Set PhasePoint}
  {F G : PhasePoint → PhasePoint}

def blur (K : Set PhasePoint) (F G : PhasePoint → PhasePoint) (p q : ℝ) :=
  gram volume (smooth K F p q) (smooth K G p q)

lemma tri (h : below p q x y) {w : PhasePoint} (g : below p q y w) :
    below (2*p) (2*q) x w :=
  ⟨by rw [two_mul]; exact (dist_triangle _ y.1 _).trans (add_le_add h.1 g.1),
    by rw [two_mul]; exact (dist_triangle _ y.2 _).trans (add_le_add h.2 g.2)⟩

lemma lower (pp : 0 < p) (qp : 0 < q) (a : x ∈ K) (b : y ∈ K)
    (h : below p q (F x) (G y)) :
    top p q ^ 2 * mass p q ≤ blur K F G p q (x,y) := by
  rw [← room_vol pp.le qp.le (F x),←lintegral_indicator_const rm]
  apply lintegral_mono
  intro z
  dsimp only [smooth]
  by_cases r : z ∈ room p q (F x)
  · have u := tri (rev h) r
    have v : below (2*p) (2*q) (F x) z :=
      ⟨r.1.trans (by linarith),r.2.trans (by linarith)⟩
    rw [indicator_of_mem r,indicator_of_mem
      (show (x,z) ∈ {e : PhasePoint × PhasePoint | e.1 ∈ K ∧ below (2*p) (2*q) (F e.1) e.2}
        from ⟨a,v⟩),indicator_of_mem
      (show (y,z) ∈ {e : PhasePoint × PhasePoint | e.1 ∈ K ∧ below (2*p) (2*q) (G e.1) e.2}
        from ⟨b,u⟩),pow_two]
  rw [indicator_of_notMem r]
  exact bot_le

lemma cap (pp : 0 < p) (qp : 0 < q) :
    blur K F G p q (x,y) ≤ top p q := by
  have e := norm pp qp
  have k : top p q ^ 2 * mass (2*p) (2*q) = top p q := by
    rw [pow_two,mul_assoc,e,mul_one]
  refine le_trans ?_ k.le
  rw [←room_vol (by positivity) (by positivity) (F x),←lintegral_indicator_const rm]
  apply lintegral_mono
  intro z
  dsimp only [smooth]
  rw [pow_two]
  by_cases a : below (2*p) (2*q) (F x) z
  · rw [indicator_of_mem (show z ∈ room _ _ (F x) from a)]
    apply mul_le_mul' <;> unfold indicator <;> split <;> simp
  rw [indicator_of_notMem (show z ∉ room _ _ (F x) from a),
    indicator_of_notMem (show (x,z) ∉ {e : PhasePoint × PhasePoint |
      e.1 ∈ K ∧ below (2*p) (2*q) (F e.1) e.2} from fun h => a h.2),zero_mul]

lemma hit (h : blur K F G p q (x,y) ≠ 0) :
    x ∈ K ∧ y ∈ K ∧ below (4*p) (4*q) (F x) (G y) := by
  obtain ⟨z,hz⟩ : ∃ z, smooth K F p q (x,z) * smooth K G p q (y,z) ≠ 0 := by
    by_contra! d
    exact h (by simp only [blur,gram,d,lintegral_zero])
  have f : x ∈ K ∧ below (2*p) (2*q) (F x) z :=
    of_not_not fun e => hz (by rw [smooth,indicator_of_notMem e,zero_mul])
  have g : y ∈ K ∧ below (2*p) (2*q) (G y) z :=
    of_not_not fun e => hz (by rw [show smooth K G p q (y,z) = 0 from indicator_of_notMem e _,mul_zero])
  refine ⟨f.1,g.1,?_⟩
  convert tri f.2 (rev g.2) using 1 <;> ring

end
end CoulombR12.CycleBox
