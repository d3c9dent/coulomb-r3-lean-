import CoulombR12.Outer.Weight

/-! Physical deciles, their exact mass and the main-cell alternative. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Outer
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (s : Ready cal u p Λ d M P) (z : Changes cal u p d P.N)
    {v θ : ℝ} {i₀ j' : Fin n} {F : Profile P i₀ j'}

theorem interval_mass (h : Graph.Setup P) (B : VlasovBackground) (u : Settings)
    (e : LocalEdge P) (xl : 0 ≤ x) (xy : x ≤ y) (yr : y ≤ 1) :
    (physical B u e).real (Dates.core B u e x y) = (y-x)*Dates.mass B u e := by
  have law := h.omega B u e
  let _ := law.finite
  let _ := law.null
  let q := edgeQ e B.T u.Tbar u.A P.t₁
  have lo : (physical B u e).real (Iic (q x)) = x*Dates.mass B u e :=
    law.full ⟨xl,xy.trans yr⟩
  have hi : (physical B u e).real (Iic (q y)) = y*Dates.mass B u e :=
    law.full ⟨xl.trans xy,yr⟩
  have sub : Iic (q x) ⊆ Iic (q y) := Iic_subset_Iic.mpr (law.mono _ xy)
  change (physical B u e).real (Icc (q x) (q y)) = _
  rw [←measureReal_congr Ioc_ae_eq_Icc,←Iic_sdiff_Iic,measureReal_sdiff sub measurableSet_Iic,
    lo,hi,sub_mul]

def decile (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  Dates.core B u e (1/10) (9/10)

lemma domain_sub (h : Graph.Setup P) (B : VlasovBackground) (u : Settings) (e : LocalEdge P)
    (x y : ℝ) : Dates.core B u e x y ⊆ domain u e := by
  have v := h.omega B u e
  exact Icc_subset_Icc (v.spec P.t₁ x).1.1 (v.spec P.t₁ y).1.2

lemma nest (h : Graph.Setup P) (B : VlasovBackground) (u : Settings) (e : LocalEdge P)
    (lo : a ≤ x) (hi : y ≤ b) : Dates.core B u e x y ⊆ Dates.core B u e a b :=
  Icc_subset_Icc ((h.omega B u e).mono _ lo) ((h.omega B u e).mono _ hi)

def remote (B : VlasovBackground) (u : Settings) (e : LocalEdge P) :=
  Dates.mass B u e/25 ≤ (physical B u e).real (inner B e 4)ᶜ

include s z in
theorem decile_band (iso : Isolated B e u.ε) (h : a ≤ 1/10)
    (weight : P.N^(-a) ≤ Dates.mass B u e) (near : ¬remote B u e) :
    decile B u e ⊆ band e M := by
  have v := s.setup.omega B u e
  let _ := v.finite
  have sub : (band e M)ᶜ ⊆ (band e M)ᶜ ∩ inner B e 4 ∪ (inner B e 4)ᶜ :=
    fun t hx => (em (t ∈ inner B e 4)).imp (fun m => ⟨hx,m⟩) id
  have b := (measureReal_mono (μ:=physical B u e) sub).trans (measureReal_union_le _ _)
  have htail : (physical B u e).real (band e M)ᶜ < Dates.mass B u e /10 := by
    have pos : 0 < Dates.mass B u e := v.pos
    exact b.trans_lt (by linarith only [local_tail s z iso h weight,not_le.mp near,pos])
  have t : (band e M)ᶜ = {x | M * duration e < |x - centre e|} := by
    ext x; simp [band]
  rw [t] at htail
  intro x hx
  have u := v.central htail hx
  change |x-centre e| ≤ M*duration e
  rw [abs_le]
  exact ⟨by linarith [u.1],by linarith [u.2]⟩


end
end CoulombR12.Outer
