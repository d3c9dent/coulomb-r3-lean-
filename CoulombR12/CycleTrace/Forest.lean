import CoulombR12.CycleTrace.Orient

/-! Both orientations of a sub-Markov kernel allow one to integrate off the two open branches. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.CycleTrace
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Lag TreeVolume
set_option linter.unusedSectionVars false
variable {V X : Type} [Fintype V] [DecidableEq V] {c : Circuit V}
  {i j : V} {s : Finset V} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

lemma forest {p : V → V} {r : V → ℕ} {f : V → X × X → ℝ≥0∞}
    {g : (V → X) → ℝ≥0∞} (z : V → X)
    (order : ∀ a ∈ s, r (p a) < r a)
    (free : ∀ a ∈ s, ∀ (y : V → X) u, g (update y a u) = g y)
    (mf : ∀ a, Measurable (f a)) (mg : Measurable g)
    (row : ∀ a b, (∫⁻ t, f a (t,b) ∂μ) ≤ 1) :
    lmarginal (fun _ => μ) s (fun y => g y * ∏ a ∈ s, f a (y a,y (p a))) z ≤ g z := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|ns
    · simp [lmarginal_empty]
    obtain ⟨a,ha,large⟩ := s.exists_max_image r ns
    have sub := Finset.erase_subset a s
    have me : Measurable (fun y : V → X => g y * ∏ b ∈ s, f b (y b,y (p b))) :=
      mg.mul (Finset.measurable_prod _ fun b _ =>
        (mf b).comp ((measurable_pi_apply b).prodMk (measurable_pi_apply (p b))))
    have h := ih _ (Finset.erase_ssubset ha) (fun b hb => order b (sub hb))
      (fun b hb => free b (sub hb))
    rw [lmarginal_erase' _ me ha]
    refine le_trans (lmarginal_mono (g:=fun y => g y *
      ∏ b ∈ s.erase a, f b (y b,y (p b))) ?_ z) h
    intro y
    have idn (t : X) : g (update y a t) *
        ∏ b ∈ s, f b (update y a t b,update y a t (p b)) =
        f a (t,y (p a)) * (g y * ∏ b ∈ s.erase a, f b (y b,y (p b))) := by
      have n (b : V) (hb : b ∈ s) : p b ≠ a :=
        fun e => ne_of_lt ((order b hb).trans_le (large b hb)) (congrArg _ e)
      rw [free _ ha,← Finset.mul_prod_erase _ _ ha,update_self,update_of_ne (n a ha),mul_left_comm]
      congr 2
      exact Finset.prod_congr rfl fun b hb => by
        rw [update_of_ne (Finset.mem_erase.mp hb).1,update_of_ne (n b (sub hb))]
    simp_rw [idn]
    rw [lintegral_mul_const (f:=fun t => f a (t,y (p a))) _ ((mf a).comp (measurable_id.prodMk measurable_const))]
    exact (mul_le_mul' (row a _) le_rfl).trans_eq (one_mul _)

structure Contract (μ : Measure X) (K : V → X × X → ℝ≥0∞) : Prop where
  meas : ∀ b, Measurable (K b)
  row : ∀ b v, (∫⁻ u, K b (u,v) ∂μ) ≤ 1
  col : ∀ b u, (∫⁻ v, K b (u,v) ∂μ) ≤ 1

variable {K : V → X × X → ℝ≥0∞}

def part (c : Circuit V) (K : V → X × X → ℝ≥0∞) (s : Finset V) (z : V → X) :=
  ∏ a ∈ s, K a (z a,z (c.after a))

lemma Contract.me (h : Contract μ K) (c : Circuit V) (s : Finset V) :
    Measurable (part c K s) :=
  Finset.measurable_prod _ fun a _ =>
    (h.meas a).comp ((measurable_pi_apply a).prodMk (measurable_pi_apply _))

lemma Contract.trim (h : Contract μ K) (c : Circuit V) (ne : j ≠ i) (z : V → X) :
    lmarginal (fun _ => μ) (c.trail i) (fun y =>
      K i (y i,y (c.after i)) ^ 2 * part c K (rest i j) y) z ≤
      K i (z i,z (c.after i)) ^ 2 := by
  let f := fun b : V => if left c i j b then K b else K (c.pred b) ∘ Prod.swap
  have m (b) : Measurable (f b) := by
    dsimp only [f]
    split
    · exact h.meas _
    exact (h.meas _).comp measurable_swap
  have a (b : V) (v : X) : (∫⁻ t, f b (t,v) ∂μ) ≤ 1 := by
    dsimp only [f]
    split
    · exact h.row _ _
    exact h.col _ _
  have e (y : V → X) : part c K (rest i j) y =
      ∏ b ∈ c.trail i, f b (y b,y (parent c i j b)) := by
    symm
    refine Finset.prod_nbij' (link c i j) (child c i j)
      (fun b hb => (forward c i j b hb).1) (fun b hb => (backward c i j ne b hb).1)
      (fun b hb => (forward c i j b hb).2) (fun b hb => (backward c i j ne b hb).2) ?_
    intro b _
    by_cases l : left c i j b <;> simp [f,link,parent,l]
  simp_rw [e]
  refine forest (g:=fun y => K i (y i,y (c.after i)) ^ 2) z (drops c i j) ?_ m
    (((h.meas i).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply (c.after i)))).pow_const _) a
  intro b hb y t
  simp only [Circuit.trail,Finset.mem_erase,Finset.mem_univ,and_true] at hb
  rw [update_of_ne hb.2.symm,update_of_ne hb.1.symm]

end
end CoulombR12.CycleTrace
