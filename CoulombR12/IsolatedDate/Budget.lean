import CoulombR12.IsolatedDate.Bill

/-! Integrating the one-dimensional envelope and returning to actual dates and phase coordinates. -/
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

def constant (M C R : ℝ) (m : ℕ) := allowance M R * pathFee C m * Real.pi * 4^(m-1)

lemma constant_pos (M R : ℝ) (m : ℕ) (cp : 1 ≤ C) : 0 < constant M C R m := by
  unfold constant
  positivity [allowance_pos M R,path_pos cp m]

variable [Fintype V] [Nonempty V]

lemma separate (F : FlowData a T) (mk : MeasurableSet K) (M C d r Q p q A : ℝ)
    (P U : V → ℝ) :
    (∫⁻ w, bill F K M C d r Q p q A P U w) =
      ∫⁻ Δ in dates V, ∫⁻ v, ticket F K M d r Q (lag p P U Δ) q A (amount C q U) v := by
  rw [Measure.volume_eq_prod,lintegral_prod _ (bill_m F mk ..).aemeasurable,
    ←lintegral_indicator dates_m]
  refine lintegral_congr fun Δ => ?_
  by_cases h : Δ ∈ dates V <;> simp [bill,h]

variable [DecidableEq V]

lemma budget (h : Wide F C (Fintype.card V) M) (mk : MeasurableSet K)
    (sub : K ⊆ closedBall (0:PhasePoint) R) (pay : PairPrice F K M d b E)
    (ep : 1 ≤ E) (s : Bounds C r Q p q b A P U) :
    (∫⁻ w, bill F K M C d r Q p q A P U w) ≤
      ENNReal.ofReal (constant M C R (Fintype.card V) * E * (1+extra Q A b)) := by
  let i := Classical.arbitrary V
  have up := (s.scale i).qp
  have g := allowance_pos M R
  have e := zero_lt_one.trans_le ep
  have k := path_pos h.cp (Fintype.card V)
  have f := integrate i s.first.qp s.an s.bp up
  rw [separate F mk]
  refine le_trans (b:=ENNReal.ofReal (allowance M R * E * (pathFee C (Fintype.card V)*U i)) * _)
    ?_ ((mul_le_mul' le_rfl f).trans_eq ?_)
  · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun Δ => ?_
    have l := lag_floor s Δ
    have z := route h mk sub pay ep s.first up s.star.qp s.an s.bp l
      (amount_nn h.cp s.star.qp U) (lag_le p P U Δ i)
    dsimp only
    rw [←ENNReal.ofReal_mul (by positivity)]
    exact z.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (amount_le i s) (by positivity))
      (shape_pos s.first.qp s.an s.bp _ _).le))
  rw [←ENNReal.ofReal_mul (by positivity)]
  unfold constant
  congr 1
  field_simp

/-- Domination and volume integral in the original variables at the
isolated time, before the transformation to independent initial phases. -/
def Estimate (F : FlowData a T) (K : Set PhasePoint) (C d D r Q p q A : ℝ)
    (P U : V → ℝ) (price : ℝ) :=
  ∃ f : Input V → ℝ≥0∞, Measurable f ∧
    (∀ w v, Admits F K C d D r Q p q A P U w v → v ≤ f w) ∧
    (∫⁻ w, f w) ≤ ENNReal.ofReal price

lemma estimate (h : Wide F C (Fintype.card V) M) (room : Room F C (Fintype.card V) D)
    (mk : MeasurableSet K) (sub : K ⊆ closedBall (0:PhasePoint) R)
    (pay : PairPrice F K M d b E) (ep : 1 ≤ E) (s : Bounds C r Q p q b A P U) :
    Estimate F K C d D r Q p q A P U (constant M C R (Fintype.card V)*E*(1+extra Q A b)) := by
  let f := bill F K M C d r Q p q A P U
  have mf : Measurable f := bill_m F mk ..
  have mp : MeasurePreserving (frame (V:=V) F) volume volume := pack_mp F
  have mg := mf.comp (unpack_m F)
  refine ⟨_,mg,?_,?_⟩
  · intro w v
    obtain ⟨u,rfl⟩ := (frame F).surjective w
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact covered h room s (w:=u)
  rw [← mp.lintegral_comp mg]
  simp only [comp_apply,Equiv.symm_apply_apply]
  exact budget h mk sub pay ep s

end
end CoulombR12.IsolatedDate
