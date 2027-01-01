import CoulombR12.IsolatedDate.Chart

/-! The admissible isolated test and path. A radius floor at the star already suffices. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IsolatedDate
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section1 CoulombR3.Section3 Lag
open CoulombR3.Section2.Background
open CycleLocal (orbit orbit_eq zero_mem extInt run)
open CycleVisit (coast gain gp travel travel_bound)
open Returns (Force)
attribute [local irreducible] Force.go Density.move
variable {a T s t r d L C M p q D Q u v H E J B : ℝ} {n m : ℕ}
  {F : FlowData a T} {x y z w x₁ y₁ x₂ y₂ : PhasePoint} {I J₁ : R3}
open ShortFlow (width Step Room Sizes rate along factor side charge)
variable {V : Type} {i j : V} {l r₀ : List V} {b : ℝ}
  {τ P U : V → ℝ} {Z Z' Y Y' : V → PhasePoint}
open ShortBranch (Arms Band endGap trueGap rectangle chart)
open Spread (atom)
variable {a₀ : Arms V} {A₀ A₁ : Set (V → PhasePoint)} {E₀ : Set PhasePoint} {S : ℝ}
open Returns (Threshold Weights Buffered returnCondition)
open Returns.Chart (Dates Twin)
open ShortPath (integral ratio propagated coefficient)
variable {α β γ ξ η δ κ σ A N R W₁ : ℝ} {K : Set PhasePoint}
  {f : ℝ → ℝ≥0∞} {W : Weights} {μ : Measure PhasePoint} {S₀ : Threshold W μ}
  {z₀ : Twin} {e : Dates} {Δ : V → ℝ}

structure Bounds (C r Q p q b A : ℝ) (P U : V → ℝ) : Prop where
  first : Sizes C r Q
  star : Sizes C p q
  scale : ∀ i, Sizes C (P i) (U i)
  big : ∀ i, U i ≤ q
  bp : 0 < b
  floor : b ≤ p
  an : 0 ≤ A

def near (F : FlowData a T) (C A : ℝ) (x z : PhasePoint) :=
  ∃ u ∈ Icc (-a) T, ‖coast F u x - coast F u z‖ ≤ C*A

lemma near_at (F : FlowData a T) (hs : s ∈ Icc (-a) T)
    (h : ‖x-coast F s z‖ ≤ C*A) :
    ∃ y, coast F s y = x ∧ near F C A y z := by
  obtain ⟨y,k⟩ := (CycleMotion.forward F 0 s).2.2 x
  change coast F s y = x at k
  exact ⟨y,k,s,hs,by rwa [k]⟩

lemma near.bound (h : near F C A x z) (ht : t ∈ Icc (-a) T) :
    ‖coast F t x-coast F t z‖ ≤ gain F*(C*A) := by
  obtain ⟨u,hu,k⟩ := h
  exact (travel_bound F hu ht _ _).trans (mul_le_mul_of_nonneg_left k (gp F).le)

variable [Fintype V]

/-- An arbitrary value at the outer variables. The first coordinate is the list
of actual nonstar dates. The two dates are the isolated and star dates.
The two phases are the relative and absolute phases at the isolated date.
No common selection or measurability of the prescribed endpoints is needed. -/
def Admits [DecidableEq V] (F : FlowData a T) (K : Set PhasePoint)
    (C d D r Q p q A : ℝ) (P U : V → ℝ) (w : Input V) (v : ℝ≥0∞) :=
  let τ := w.1
  let e := w.2.1
  let ℓ := w.2.2
  e ∈ CycleLong.dates a T ∧ d ≤ |e.2-e.1| ∧
  (e.1 < 0 → |e.1| *Q ≤ C*r) ∧ (e.2 < 0 → |e.2| *q ≤ C*p) ∧
  (∀ i, τ i ∈ Icc (-a) T) ∧ (∀ i, |e.2-τ i| ≤ D) ∧
  ℓ.1 ∈ box (C*r) (C*Q) ∧
  ∃ z ∈ K ×ˢ K, launch F e.1 z = ℓ ∧
  ∃ (x y : PhasePoint) (a₀ : Arms V), near F C A x z.1 ∧ near F C A y z.2 ∧
    v ≤ ENNReal.ofReal (C*(r^3*Q)⁻¹)*integral F C e.2 p q P U τ a₀ x y

variable [Nonempty V]

def lag (p : ℝ) (P U : V → ℝ) (Δ : V → ℝ) := propagated p 0 P U Δ

lemma lag_m (p : ℝ) (P U : V → ℝ) : Measurable (lag p P U) := by
  refine Continuous.measurable ?_
  exact continuous_const.max (Continuous.finset_sup'_apply
    (f:=fun i Δ => max (P i) (|0-(Δ : V → ℝ) i| * U i)) Finset.univ_nonempty
    fun i _ => continuous_const.max ((continuous_const.sub (continuous_apply i)).abs.mul
      continuous_const))

lemma lag_eq (p t : ℝ) (P U Δ : V → ℝ) :
    propagated p t P U (arrival t Δ) = lag p P U Δ := by
  simp [lag,propagated,arrival]

lemma lag_le (p : ℝ) (P U Δ : V → ℝ) (i : V) : |Δ i| *U i ≤ lag p P U Δ := by
  simpa only [lag,zero_sub,abs_neg] using
    (max_le_iff.mp (ShortPath.le_propagated p 0 P U Δ i)).2

lemma lag_floor (h : Bounds C r Q p q b A P U) (Δ : V → ℝ) :
    b ≤ lag p P U Δ := h.floor.trans (le_max_left ..)

omit [Fintype V] [Nonempty V] in
lemma date_box (F : FlowData a T) (ht : t ∈ Icc (-a) T)
    (h : ∀ i, arrival t Δ i ∈ Icc (-a) T) : Δ ∈ dates V := by
  intro i _
  obtain ⟨l,r⟩ := h i
  unfold arrival at l r
  constructor <;> linarith [ht.1,ht.2,F.haT,F.hT]

end
end CoulombR12.IsolatedDate
