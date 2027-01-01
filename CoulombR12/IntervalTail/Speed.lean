import CoulombR12.IntervalTail.Sizes

/-! A low mass neighbour with a large derivative charge has short isolated duration. -/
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

include reg cost hit adj big in
lemma speed (iso : Isolated F.base f A.ε) : B.N^(-(1/24:ℝ)) ≤ f.initialScale := by
  have ap := reg.cert f iso
  have pay := cal.lower_bound A.ap A.tp reg.setup.n₃ f ap
  obtain ⟨G,q,_⟩ := ap
  rw [Passages.Angles.from_weight G q] at pay
  have low := (mul_le_mul_of_nonneg_right cost.lower G.Wscale_pos.le).trans pay
  have a := hit.low f adj
  rw [←reg.size] at a
  have hi : B.N^(-p.chi) * G.Wscale ≤ B.N^p.lamStar := low.trans a
  have z : G.Q * G.Wscale = primary f := by rw [←G.Dscale_eq,G.peak_eq,q];rfl
  have y := mul_le_mul_of_nonneg_left hi G.hQ.le
  rw [mul_left_comm,z] at y
  have b := (mul_le_mul_of_nonneg_left (height reg cost iso big)
    (Real.rpow_nonneg B.hN.le (-p.chi))).trans y
  rw [q,←Real.rpow_add B.hN] at b
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos B.hN p.lamStar)
  rw [←Real.rpow_add B.hN]
  refine le_trans (Real.rpow_le_rpow_of_exponent_le reg.jump.one ?_) b
  have m := p.hlamStar_lt
  have h := p.hlam_lt
  norm_num at h m
  unfold LocalTestParams.chi
  linarith [p.hnu_lt,cost.psi]

include reg cost hit adj big off in
lemma width_f (iso : Isolated F.base f A.ε) : duration f ≤ B.N^(-(1/4:ℝ)) := by
  have z := Dates.peak_off (d:=A.ψ/400) (reg.cert _ iso) reg.jump.one A.pp cost.psi
    (height reg cost iso big) (reg.facts f off iso).cap (by linarith [A.pp])
  have a := Dates.width_edge z reg.jump.one
  have q := speed reg hit cost big adj iso
  have qp := lt_of_lt_of_le (Real.rpow_pos_of_pos B.hN _) q
  refine (div_le_iff₀ qp).mpr ?_
  apply le_of_mul_le_mul_right _ qp
  rw [mul_assoc,←sq]
  apply a.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [B.hN]) q 2)
    (by positivity [B.hN]))
  rw [←Real.rpow_mul_natCast B.hN.le,←Real.rpow_add B.hN]
  norm_num

end
end CoulombR12.IntervalTail
