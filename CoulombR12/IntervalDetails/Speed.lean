import CoulombR12.IntervalDetails.Large

/-! The lower speed N^(-λ*−ψ/100) follows by comparing the entire D* mass, including the negative-time part, to the physical weight and using one simultaneous logarithmic estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

def coefficient {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings) :=
  ((b.c^2)⁻¹*b.Cq+b.K3)*A.A/b.lower

lemma logarithm {Y : VlasovBackground} (b : Calibration Y) (A : Graph.Settings) :
    ∀ᶠ N : ℝ in atTop, coefficient b A * Real.log N ≤ N^(A.ψ/200) := by
  have u : 0 < coefficient b A := by
    unfold coefficient
    positivity [b.cp,zero_lt_one.trans_le b.cq,b.pos3,A.ap,b.lp]
  exact (eventually_log_lt_power (by positivity [A.pp] : 0 < A.ψ/200) u).mono
    (fun _ l => l.le)

include reg iso in
lemma profile :
    (f.dStar A.Tbar).real univ ≤
      coefficient cal A * Real.log B.N * f.initialScale * Dates.mass F.base A f := by
  have ap := reg.cert f iso
  have pay := cal.lower_bound A.ap A.tp reg.setup.n₃ f ap
  obtain ⟨G,q,c,_,x,b,l,_,_⟩ := ap
  have bd := (G.DStar_mass A.tp).2
  have k : G.K₃ = cal.K3 := (constants G b l c).2
  rw [k,c,x,G.Dscale_eq] at bd
  rw [from_weight G q] at pay
  have cp := cal.lp
  have lp := Real.log_pos (show 1 < B.N by linarith [reg.setup.n₃])
  have xp := G.hQ
  have up := zero_lt_one.trans_le cal.cq
  have ap₀ := A.ap
  rw [←q]
  refine bd.trans (le_trans ?_ (mul_le_mul_of_nonneg_left pay
    (show 0 ≤ coefficient cal A * Real.log B.N * G.Q by
      unfold coefficient; positivity [cal.cp,cal.pos3])))
  unfold coefficient
  exact le_of_eq (by field_simp)

include reg hit big adj iso in
theorem speed (fee : coefficient cal A * Real.log B.N ≤ B.N^(A.ψ/200)) :
    B.N^(-p.lamStar-A.ψ/100) ≤ f.initialScale := by
  have q := reg.setup.pos f
  have hi : Dates.mass F.base A f ≤ B.N^p.lamStar := by rw [reg.size];exact hit.low f adj
  have np := B.hN
  have u := (big.trans_le (profile reg iso)).trans_le (mul_le_mul
    (mul_le_mul_of_nonneg_right fee q.le) hi measureReal_nonneg (by positivity))
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos np (A.ψ/200+p.lamStar))
  rw [←Real.rpow_add np,show A.ψ/200+p.lamStar+(-p.lamStar-A.ψ/100) = -A.ψ/200 by ring,
    Real.rpow_add np (A.ψ/200) p.lamStar,mul_right_comm]
  exact u.le

end
end CoulombR12.IntervalDetails
