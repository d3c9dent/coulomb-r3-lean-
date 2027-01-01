import CoulombR12.IsolatedDate.Shape

/-! One nonstar time difference absorbs its speed denominator. All other date differences lie in a bounded box. -/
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

def dates (V : Type) := Set.pi (univ : Set V) fun _ => Icc (-2:ℝ) 2

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma dates_m : MeasurableSet (dates V) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

lemma slice (i : V) (mf : Measurable f) :
    (∫⁻ Δ in dates V, f (Δ i)) ≤ (∫⁻ r, f r) * ENNReal.ofReal (4^(Fintype.card V-1)) := by
  let g := (dates V).indicator (fun Δ => f (Δ i))
  have mg : Measurable g := (mf.comp (measurable_pi_apply i)).indicator dates_m
  have cost (Δ : V → ℝ) : (∫⁻ x, g (update Δ i x)) ≤ ∫⁻ x, f x := by
    apply lintegral_mono
    intro x
    exact (indicator_le_self _ _ _).trans_eq (by rw [update_self])
  have h := Lag.slice_box (fun _ => volume) Finset.univ (0:V → ℝ)
    (fun _ => Icc (-2:ℝ) 2) (Finset.mem_univ i) (fun _ _ => measurableSet_Icc) mg
    (fun Δ _ nz j _ => (of_not_not fun a => nz (indicator_of_notMem a _)
       : Δ ∈ dates V) j (mem_univ _)) (fun Δ _ => cost Δ)
  rw [←lintegral_indicator dates_m]
  change (∫⁻ Δ, g Δ ∂Measure.pi (fun _ => volume)) ≤ _
  rw [lintegral_eq_lmarginal_univ (0:V → ℝ)]
  refine h.trans_eq ?_
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Real.volume_Icc,show (2:ℝ)- -2 = 4 by norm_num,ENNReal.ofReal_pow (by norm_num)]

lemma integrate (i : V) (qp : 0 < Q) (an : 0 ≤ A) (bp : 0 < b) (up : 0 < u) :
    (∫⁻ Δ in dates V, ENNReal.ofReal (shape Q A b u (Δ i))) ≤
      ENNReal.ofReal (Real.pi/u*(1+extra Q A b)*4^(Fintype.card V-1)) := by
  refine (slice i (shape_m Q A b u).ennreal_ofReal).trans_eq ?_
  rw [shape_integral qp an bp up,←ENNReal.ofReal_mul (by positivity [extra_nn qp an bp])]

lemma remove (i : V) (cp : 1 ≤ C) (qp : 0 < q)
    (pos : ∀ j, 0 < U j) (big : ∀ j, U j ≤ q) (sm : q ≤ C) :
    ratio q U ≤ U i * (C^2)^(Fintype.card V-1) := by
  have c₀ := zero_lt_one.trans_le cp
  have ip := pos i
  have t : ∏ j ∈ Finset.univ.erase i, U j^2 ≤ (C^2)^(Fintype.card V-1) := by
    refine (Finset.prod_le_prod₀ (s:=Finset.univ.erase i) (g:=fun _ => C^2) (fun j _ => sq_nonneg (U j))
      (fun j _ => pow_le_pow_left₀ (pos j).le ((big j).trans sm) 2)).trans_eq ?_
    rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
  rw [ShortPath.ratio,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  field_simp
  exact mul_le_mul (big i) t (Finset.prod_nonneg fun _ _ => sq_nonneg _) qp.le

end
end CoulombR12.IsolatedDate
