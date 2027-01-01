import CoulombR12.IsolatedDate.Data

/-! Two ordinary visits are necessary. The incident phase errors propagate on the signed interval. -/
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

open ShortPath (radius radius_pos triangle)
open OccupiedCycle (separated both)

structure Wide (F : FlowData a T) (C : ℝ) (m : ℕ) (M : ℝ) : Prop where
  cp : 1 ≤ C
  large : C ≤ M
  path : radius F C m ≤ M
  error : 2*gain F*C ≤ M

lemma wide (F : FlowData a T) (cp : 1 ≤ C) (m : ℕ) :
    ∃ M, Wide F C m M :=
  ⟨max C (max (radius F C m) (2*gain F*C)),cp,le_max_left ..,
    (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

lemma Wide.mp (h : Wide F C m M) : 1 ≤ M := h.cp.trans h.large

lemma Wide.bound (h : Wide F C m M) (an : 0 ≤ A) (ln : 0 ≤ L) :
    radius F C m * L + 2*(gain F*(C*A)) ≤ M*(L+A) := by
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right h.path ln)
    ((show 2*(gain F*(C*A)) = 2*gain F*C*A by ring).trans_le
      (mul_le_mul_of_nonneg_right h.error an))

lemma Wide.lift (h : Wide F C m M) (an : 0 ≤ A) (ln : 0 ≤ L) (qn : 0 ≤ q)
    (ht : t ∈ Icc (-a) T) (hx : near F C A x z) (hy : near F C A y w)
    (pos : ‖(coast F t x-coast F t y).1‖ ≤ radius F C m * L)
    (vel : ‖coast F t x-coast F t y‖ ≤ radius F C m * q) :
    coast F t z - coast F t w ∈ box (M*(L+A)) (M*(q+A)) := by
  have k := hx.bound ht
  have l := hy.bound ht
  apply box_mem.mpr
  refine ⟨?_,(norm_snd_le _).trans ((triangle _ _ _ _ k l vel).trans (h.bound an qn))⟩
  have i := (norm_fst_le (coast F t x-coast F t z)).trans k
  have j := (norm_fst_le (coast F t y-coast F t w)).trans l
  exact (triangle (coast F t z).1 (coast F t w).1 (coast F t x).1 (coast F t y).1 i j pos).trans
    (h.bound an ln)

lemma Wide.first (h : Wide F C m M) (s : Sizes C r Q)
    (hz : z ∈ box (C*r) (C*Q)) : z ∈ box (M*r) (M*Q) :=
  box_mem.mpr ⟨(box_mem.mp hz).1.trans (mul_le_mul_of_nonneg_right h.large s.pp.le),
    (box_mem.mp hz).2.trans (mul_le_mul_of_nonneg_right h.large s.qp.le)⟩

lemma Wide.dates (h : Wide F C m M) (rr : Sizes C r Q)
    (an : 0 ≤ A) (pp : 0 < p) (pl : p ≤ L)
    (date : e ∈ CycleLong.dates a T) (sep : d ≤ |e.2-e.1|)
    (first : e.1 < 0 → |e.1| *Q ≤ C*r) (star : e.2 < 0 → |e.2| *q ≤ C*p) :
    e ∈ separated a T d M r Q (L+A) (q+A) := by
  refine ⟨date,sep,fun k => (first k).trans (mul_le_mul_of_nonneg_right h.large rr.pp.le),?_⟩
  intro k
  have p₀ : |e.2| ≤ 1 := by
    rw [abs_of_neg k]
    linarith [date.2.1,F.haT,F.hT]
  rw [mul_add,mul_add]
  exact add_le_add ((star k).trans
    (mul_le_mul h.large pl pp.le (zero_lt_one.trans_le h.mp).le))
    (mul_le_mul_of_nonneg_right (p₀.trans h.mp) an)

def hits (F : FlowData a T) (K : Set PhasePoint) (M d r Q L q A : ℝ) :=
  {w : Dates × Twin | w.1 ∈ separated a T d M r Q (L+A) (q+A) ∧ w.2 ∈ K ×ˢ K ∧
    (launch F w.1.1 w.2).1 ∈ box (M*r) (M*Q) ∧
    (launch F w.1.2 w.2).1 ∈ box (M*(L+A)) (M*(q+A))}

def ticket (F : FlowData a T) (K : Set PhasePoint) (M d r Q L q A H : ℝ) :=
  (hits F K M d r Q L q A).indicator
    (fun _ => ENNReal.ofReal ((r^3*Q)⁻¹*(H/L^3)))

end
end CoulombR12.IsolatedDate
