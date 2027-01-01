import CoulombR12.IntervalTail.Local

/-! The distinguished edge passes the centre test and determines the time anchor. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.IntervalTail
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph PrefixMass
open TreeVolume (Ranges spanR boundsR)
variable {e f : LocalEdge B} {p : LocalTestParams} {Q h η : ℝ}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)
open Reduction
open VelocityTest (name name_ne logOK keptSet)
open Seeds (Compatible graphOf internal)
variable {I₀ J₀ H : Full n} {a₀ : Specification.Route w H}
    {e₁ e₂ : Sym2 (Fin n)}
    (caps : 4*w.α < min A.κ (10*A.a))
    (ep : 0 < η)
open Passages.Angles (centre duration)
variable {s₁ s₂ : ℝ} {l : ℕ}
open Passages.Individual (Isolated)
open IntervalEvent (slice Hit Duo installment)
open Passages.Angles (primary impact)
variable {r₁ : ℝ} {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B) (hit : Hit F A p s₁ s₂ e)


variable (cost : Costs cal A p B.N) (big : ¬Moments.Minor w A f)
    (off : ¬Marks.marked F.base A.ψ f) (adj : e.Adj f) (read : Dates.Reading F.base A w f J d M t)
    (u : d ≤ p.nu) (sp : p.a = w.p.a)

include reg hit cost in
lemma major : B.N^(1-5*p.chi)*e.initialScale^3 ≤ primary e := by
  have ap := reg.cert e hit.iso
  have z := Dates.mass_upper A reg.setup.n₃ ap
  obtain ⟨G,q,_⟩ := ap
  have y : G.Dscale = primary e := by rw [G.peak_eq,q];rfl
  have j := hit.high
  rw [←reg.size,←q] at j
  rw [←q] at z ⊢
  have x : B.N^(1-4*p.chi)*G.Q^2 ≤ B.N^p.chi*G.Wscale :=
    j.trans (z.trans (mul_le_mul_of_nonneg_right cost.major G.Wscale_pos.le))
  rw [←y,G.Dscale_eq]
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos B.hN p.chi)
  rw [←mul_assoc,←Real.rpow_add B.hN,show p.chi+(1-5*p.chi)=1-4*p.chi by ring]
  exact (le_of_eq (by ring : B.N^(1-4*p.chi)*G.Q^3 = G.Q*(B.N^(1-4*p.chi)*G.Q^2))).trans
    ((mul_le_mul_of_nonneg_left x G.hQ.le).trans_eq (by ring))

include reg hit cost in
lemma one : 1 ≤ primary e := by
  have v := pow_le_pow_left₀ (Real.rpow_nonneg B.hN.le _) hit.fast 3
  have t := mul_le_mul_of_nonneg_left v (Real.rpow_nonneg B.hN.le (1-5*p.chi))
  rw [←Real.rpow_mul_natCast B.hN.le,←Real.rpow_add B.hN] at t
  refine (Real.one_le_rpow reg.jump.one ?_).trans (t.trans (major reg hit cost))
  unfold LocalTestParams.chi
  push_cast
  linarith [p.hnu_pos]

include tr reg hit cost in
lemma central : Dates.centred F.base A e := by
  have q := hit.big
  rw [←reg.size] at q
  exact ⟨hit.iso,(Real.rpow_le_one_of_one_le_of_nonpos reg.jump.one
    (by linarith [A.pp])).trans (one reg hit cost),
    (Real.rpow_le_rpow_of_exponent_le reg.jump.one (by norm_num : -(1/10:ℝ) ≤ 3/10)).trans
      (q.trans (weight_total tr e))⟩

include reg hit u in
lemma locate (b₀ : r ≤ B.N^d) (vt : s ∈ Dates.band e r) :
    |s-centre e| ≤ span n p := by
  obtain ⟨G,q,_⟩ := reg.cert e hit.iso
  have e₀ : 0 ≤ duration e := ((Passages.Angles.width_eq G q) ▸ G.h_pos).le
  rw [reg.size] at b₀
  have t₀ := mul_le_mul b₀ hit.width e₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have nn := reg.jump.one
  rw [reg.size] at nn
  rw [←Real.rpow_add (zero_lt_one.trans_le nn)] at t₀
  refine le_trans vt (t₀.trans (Real.rpow_le_rpow_of_exponent_le nn ?_))
  unfold LocalTestParams.chi
  linarith [p.hnu_pos]

end
end CoulombR12.IntervalTail
