import CoulombR12.IsolatedDetails.Amount

/-! Integrate the isolated-edge density and the actual interior path tests with arbitrary endpoint phases. Retain all signed time restrictions before enlarging the support. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open IsolatedDate
open ShortFlow (Sizes)
open Returns (Threshold Weights returnCondition)
variable {a T s t r d L C M p q D Q u v H E J B A b η R : ℝ} {m : ℕ}
  {F : FlowData a T} {K : Set PhasePoint} {W : Weights}
  {V : Type} [Fintype V] [DecidableEq V] {P U : V → ℝ}
set_option linter.unusedSectionVars false

def pin (C r Q : ℝ) :=
  {z : PhasePoint | ‖z.1‖ ≤ C*r ∧ ‖z.2‖ ≤ C*Q}.indicator
    (fun _ => ENNReal.ofReal (C*(r^3*Q)⁻¹))

def domain (F : FlowData a T) (K : Set PhasePoint) (C d D r Q p q A : ℝ)
    (P U : V → ℝ) (w : Input V) (x y : PhasePoint) :=
  let τ := w.1
  let e := w.2.1
  e.1 ∈ Icc (-a) T ∧ e.2 ∈ Icc (-a) T ∧ d ≤ |e.2-e.1| ∧
  (e.1 < 0 → |e.1| * Q ≤ C*r) ∧ (e.2 < 0 → |e.2| * q ≤ C*p) ∧
  (∀ i, τ i ∈ Icc (-a) T) ∧ (∀ i, |e.2 - τ i| ≤ D) ∧
  (∀ i, τ i < 0 → |τ i| * U i ≤ C*P i) ∧
  ∃ z ∈ K ×ˢ K, launch F e.1 z = w.2.2 ∧ near F C A x z.1 ∧ near F C A y z.2

def value (F : FlowData a T) (C p q : ℝ) (P U : V → ℝ) (ρ : Input V → ℝ≥0∞)
    (x y : Input V → PhasePoint) (l : Input V → ShortBranch.Arms V) (w : Input V) :=
  ρ w * ShortPath.integral F C w.2.1.2 p q P U w.1 (l w) (x w) (y w)

theorem apply_density (h : Estimate F K C d D r Q p q A P U H)
    (ρ : Input V → ℝ≥0∞) (x y : Input V → PhasePoint) (l : Input V → ShortBranch.Arms V)
    (height : ∀ w, ρ w ≤ pin C r Q w.2.2.1)
    (support : ∀ w, ρ w ≠ 0 → domain F K C d D r Q p q A P U w (x w) (y w)) :
    (∫⁻ w, value F C p q P U ρ x y l w) ≤ ENNReal.ofReal H := by
  refine h.bound ?_
  intro w hw
  have nz : ρ w ≠ 0 := fun e => hw (by simp only [value,e,zero_mul])
  obtain ⟨h₀,h₁,sep,s₀,s₁,dates,close,_,z,mz,hz,nx,ny⟩ := support w nz
  have z₀ := height w
  unfold pin at z₀
  have ok : w.2.2.1 ∈ {z : PhasePoint | ‖z.1‖ ≤ C*r ∧ ‖z.2‖ ≤ C*Q} := by
    by_contra n
    rw [indicator_of_notMem n] at z₀
    exact nz (nonpos_iff_eq_zero.mp z₀)
  rw [indicator_of_mem ok] at z₀
  exact ⟨⟨h₀,h₁⟩,sep,s₀,s₁,dates,close,box_mem.mpr ok,z,mz,hz,x w,y w,l w,nx,ny,
    mul_le_mul' z₀ le_rfl⟩

theorem isolated (F : FlowData a T) (S : Threshold W (Initial.law F.extended))
    (h : returnCondition W F.toDensity) (hd : 0 < d) (small : a ≤ d/4)
    (cp : 1 ≤ C) (pb : 0 < B) (pe : 0 < η)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ κ D H : ℝ, 0 < κ ∧ 0 < D ∧ 0 < H ∧ OccupiedCycle.valid F S κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j ≤ 2 →
      ∀ (r Q p q b A : ℝ) (P U : V → ℝ), Bounds C r Q p q b A P U →
        (n:ℝ)^(-B) ≤ b →
        ∀ (ρ : Input V → ℝ≥0∞) (x y : Input V → PhasePoint) (l : Input V → ShortBranch.Arms V),
          (∀ w, ρ w ≤ pin C r Q w.2.2.1) →
          (∀ w, ρ w ≠ 0 → domain F (Comparison.region F S κ n j) C d D r Q p q A P U w
            (x w) (y w)) →
          (∫⁻ w, value F C p q P U ρ x y l w) ≤
            ENNReal.ofReal (H*(n:ℝ)^η*(1+A^3/(Q*b^2))) := by
  obtain ⟨κ,D,H,kp,dp,hp,valid,ev⟩ := lemma_isolated F S h hd small cp pb pe V
  refine ⟨κ,D,H,kp,dp,hp,valid,?_⟩
  filter_upwards [ev] with n hn j hj r Q p q b A P U hb fl
  exact apply_density (hn j hj r Q p q b A P U hb fl)

end
end CoulombR12.IsolatedDetails
