import CoulombR12.PlainPrice.Terms

/-! A shell of genuinely observed high events is paid either by its raw mass or by the two-visit estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PlainPrice
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}
open PlainJump (Frame Event ceiling)
open TreeVolume (spanR Ed)
open Volume (laws tagged paired)
open Coordinates.Range (Branch)
open FirstEquality (power power_le power_plus)
variable {H₁ : Full n} {br : Branch H₁} {L₁ : Volume.Shell br} {j₁ : Ed br}
    {J : Set (Sym2 (Fin n))} {Y : Set (PhasePoint × RoughPin)} {θ : ℝ}

def region (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal : Calibration F.base) (A : Graph.Settings) (Λ : Finset ℝ)
    (d M τ ξ μ ν ρ q h : ℝ) (n : ℕ) : Set (PhasePoint × RoughPin) :=
  {y | ∃ (P : GroupSystem n) (e : LocalEdge P),
    Frame F S w cal A Λ d M τ q h e y ∧
      (q ≤ wide n (ρ+2*τ) q ∨ Event F.base A τ ξ μ ν ρ e ∧ Good A T τ μ ρ q e)}

variable (bd : Bounds F S w cal₀ A₁ M τ n)
    (op : ¬tagged J br j₁) (ord : j₁.val ∈ br.order.forest.edgeSet) (out : ¬paired br j₁)

include bd op ord out in
theorem band (L : Volume.Shell br) (v d ξ μ ν ρ q h : ℝ) (Λ : Finset ℝ) :
    (volume.prod (laws w cal₀ A₁ v L J j₁)) (region F S w cal₀ A₁ Λ d M τ ξ μ ν ρ q h n) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ρ+9*τ)/q) := by
  let Y := region F S w cal₀ A₁ Λ d M τ ξ μ ν ρ q h n
  rcases Y.eq_empty_or_nonempty with s|⟨y,u⟩
  · change (volume.prod (laws w cal₀ A₁ v L J j₁)) Y ≤ _
    rw [s,measure_empty];exact bot_le
  obtain ⟨P,e,fr,c⟩ := u
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  have pp := PinDensity.scale_pos np fr.qp fr.hp
  by_cases b : q ≤ wide n (ρ+2*τ) q
  · have z : 1*q^2 ≤ wide n (ρ+2*τ) q ^ 2 := by
      rw [one_mul]; exact pow_le_pow_left₀ fr.qp.le b _
    rw [show -1+2*ρ+9*τ = -1+2*(ρ+2*τ)+5*τ by ring]
    refine OrdinaryCost.box_price (s:=-A₁.Tbar) (t:=T) bd.nn bd.fl op ord out bd.light fr.qp
      (zero_le_one.trans (TreeVolume.boundsR F.base w.β).1) pp (PlainJump.size_pos ..).le
      (add_nonneg (show 0 ≤ T from F.base.hT.le) A₁.tp.le) zero_le_one (by simp) bd.tp.le
      bd.cost z ?_ ?_
    · rintro y ⟨_,_,a,_⟩;exact a.lower
    rintro y ⟨_,_,a,_⟩;exact a.box a.domain
  have ev := (c.resolve_left b).1
  have tq := ratio np (fr.speed.1.trans (show e.initialScale ≤ 1 from min_le_left ..))
    bd.tp (lt_of_not_ge b) nn fr.qp
  refine le_trans (OrdinaryCost.ordinary (ξ:=ξ) bd.nn bd.fl op ord out fr.qp fr.hp
    bd.room bd.light ev.pos (tq.2.trans (Real.rpow_le_rpow_of_exponent_le nn
      (by linarith [bd.tp]))) ?_) ?_
  · rintro y ⟨P',e',a,p⟩
    obtain ⟨r,t⟩ := p.resolve_left b
    have hc := t.resolve_left (by rw [a.reg.size];exact b)
    exact a.reading r bd.fee tq.1 tq.2 hc.1 hc.2
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le nn (by linarith [bd.tp])) fr.qp.le)

end
end CoulombR12.PlainPrice
