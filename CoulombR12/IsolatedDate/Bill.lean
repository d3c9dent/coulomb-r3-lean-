import CoulombR12.IsolatedDate.Route

/-! The two-visit Borel envelope dominates every admissible weighted interior integral, without selecting endpoint phases measurably. -/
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

variable [Fintype V] [Nonempty V]

def bill (F : FlowData a T) (K : Set PhasePoint) (M C d r Q p q A : ℝ)
    (P U : V → ℝ) (w : Input V) :=
  (dates V).indicator (fun Δ => ticket F K M d r Q (lag p P U Δ) q A (amount C q U) w.2) w.1

lemma bill_m (F : FlowData a T) (mk : MeasurableSet K) (M C d r Q p q A : ℝ)
    (P U : V → ℝ) : Measurable (bill F K M C d r Q p q A P U) := by
  have t := ticket_vary (X:=Input V) F mk measurable_snd ((lag_m p P U).comp measurable_fst)
    M d r Q q A (amount C q U)
  convert (t.indicator (dates_m.preimage measurable_fst)) using 1
  funext w
  by_cases h : w.1 ∈ dates V <;> simp [bill,h]

variable [DecidableEq V]

omit [Nonempty V] in
lemma path_cost (h : ShortPath.Layout F C D t L p q P U τ) (rr : Sizes C r Q)
    (a₀ : Arms V) (x y : PhasePoint) :
    ENNReal.ofReal (C*(r^3*Q)⁻¹)*integral F C t p q P U τ a₀ x y ≤
      ENNReal.ofReal ((r^3*Q)⁻¹*(amount C q U/L^3)) := by
  refine (mul_le_mul' le_rfl (h.price_bound a₀ x y)).trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity [rr.pp,rr.qp,zero_lt_one.trans_le rr.cp])]
  unfold amount
  congr 1
  ring

lemma covered (h : Wide F C (Fintype.card V) M) (room : Room F C (Fintype.card V) D)
    (bnd : Bounds C r Q p q b A P U) {v : ℝ≥0∞} {w : Input V}
    (g : Admits F K C d D r Q p q A P U (pack F w) v) :
    v ≤ bill F K M C d r Q p q A P U w := by
  rcases w with ⟨Δ,e,z⟩
  dsimp only [Admits,pack] at g
  obtain ⟨date,sep,first,star,all,short,isolated,u,ku,hu,x,y,a₀,hx,hy,hv⟩ := g
  have eq : u = z := (launch_b F e.1).1 hu
  subst u
  by_cases k : integral F C e.2 p q P U (arrival e.2 Δ) a₀ x y = 0
  · rw [k,mul_zero] at hv
    exact hv.trans bot_le
  have l := ShortPath.layout room bnd.star bnd.scale bnd.big date.2 all short
  rw [lag_eq] at l
  have cost := path_cost l bnd.first a₀ x y
  have s := l.required k
  have ok : (e,z) ∈ hits F K M d r Q (lag p P U Δ) q A :=
    ⟨h.dates bnd.first bnd.an bnd.star.pp l.big date sep first star,
      ku,h.first bnd.first isolated,h.lift bnd.an l.lp.le bnd.star.qp.le date.2 hx hy s.1 s.2⟩
  dsimp only [bill]
  rw [indicator_of_mem (date_box F date.2 all),ticket,indicator_of_mem ok]
  exact hv.trans cost

end
end CoulombR12.IsolatedDate
