import CoulombR12.Detail.Probes

/-! Extend an arbitrary group of probe trajectories from the chosen prefix and normalize its perturbation constant to one. -/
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

/-- Only the equations on J enter this predicate. No values of the fields
or external remainders outside J are prescribed. -/
structure Probe (B : VlasovBackground) (n K : ℕ) (R s : ℝ) (P : GroupSystem k) : Prop where
  labels : k ≤ K
  number : P.N = n
  start : P.t₀ = 0
  finish : P.t₁ = s
  field : ∀ i, ∀ t ∈ P.J, P.F i t = B.E t (P.x i t)
  remainder : ∀ i, ∀ t ∈ P.J, P.B i t = 0
  perturb : ∀ i, ∀ t ∈ P.J, ‖P.g i t‖ ≤ R*(probeLog n)^2
  initial : ∀ i, ‖P.x i 0‖ + ‖P.v i 0‖ ≤ B.C0
  separated : ∀ i j, P.sim i j → (B.C0*P.N)⁻¹ ≤ P.r i j 0

theorem realize (h : Probe B n K R s P) (ns : 3 ≤ n) (ok : ProbeScaleOK n R)
    (endpt : s ≤ B.T) (i : Fin k) :
    ∃ Q : TestGroup k, IsProbeMember B n K R s Q i ∧ Q.x = P.x ∧ Q.v = P.v := by
  have sub : P.J ⊆ Icc 0 B.T := by
    rw [GroupSystem.J,h.start,h.finish]
    exact Icc_subset_Icc_right endpt
  have g₀ : R*(probeLog n)^2 ≤ (n:ℝ)^(-(1/3:ℝ)) := ok.2.2.2.2.2
  let f : Fin k → ℝ → R3 := fun j t => B.E t (P.x j t)
  have im (j) : IntervalIntegrable (f j) volume P.t₀ P.t₁ := by
    exact (B.hE_cont.comp (continuousOn_id.prodMk (P.hx_cont j))
      (fun _ ht => ⟨sub ht,mem_univ _⟩)).intervalIntegrable_of_Icc P.ht
  let Q : TestGroup k :=
    { t₀ := P.t₀
      t₁ := P.t₁
      ht := P.ht
      N := P.N
      hN := P.hN
      L₀ := B.L0
      hL₀ := B.hL0
      cls := P.cls
      x := P.x
      v := P.v
      u := P.u
      g := P.g
      F := f
      B := fun _ _ => 0
      hx_cont := P.hx_cont
      hv_cont := P.hv_cont
      hx_int := P.hx_int
      hv_eq := P.hv_eq
      hsep := P.hsep
      hF_int := im
      hB_int := fun _ => intervalIntegrable_const
      hF_lip := fun _ _ _ _ => B.hE_lip_global _ _ _
      hu_int := by
        intro j a ha b hb
        rw [P.hu_int j a ha b hb]
        apply intervalIntegral.integral_congr
        intro t ht
        have l := uIcc_subset_uIcc (show a ∈ uIcc P.t₀ P.t₁ by rw [uIcc_of_le P.ht]; exact ha)
          (show b ∈ uIcc P.t₀ P.t₁ by rw [uIcc_of_le P.ht]; exact hb) ht
        rw [uIcc_of_le P.ht] at l
        dsimp only [f]
        rw [h.field j t l,h.remainder j t l]
      ht₀ := h.start
      s_le_one := h.finish.trans_le (endpt.trans B.hT_le_one)
      hN3 := by rw [h.number]; exact_mod_cast ns
      G := 1
      hG := zero_le_one
      C₀ := B.C0
      hC₀ := zero_lt_one.trans_le B.hC0
      Emax := B.Emax
      hEmax := B.hEmax
      hB_zero := fun _ _ => rfl
      hF_bound := fun _ _ ht => B.hE_bound _ (sub ht) _
      hg_bound := by
        intro j t ht
        rw [one_mul,h.number]
        exact (h.perturb _ _ ht).trans g₀
      hinit_xv := h.initial
      hinit_sep := fun i j e ne => h.separated i j ⟨e,ne⟩ }
  exact ⟨Q,⟨h.labels,h.number,h.finish,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,h.perturb⟩,rfl,rfl⟩

end
end CoulombR12.ProbeDetails
