import CoulombR12.Binned.Seed
import CoulombR3.Section3.SpeedTwin

/-! A large unmarked edge and a second high edge in the velocity seed. The marked neighbour test is used at the closed endpoint. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Binned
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
open VelocityTest (name name_ne)
variable {I J J₀ : Full n}
  (caps : 4*w.α < min A.κ (10*A.a))
  (ep : 0 < η)
open VelocityTest (upEdge downEdge imageEdge keptSet)
open Seeds (Compatible graphOf internal)
open FirstEquality (retained part mem_label mem_retained)
open TreeVolume (label Ed)
open Reduction.Blocks (embedEdge embed_inj)
variable {H : Full n} {a₀ : Specification.Route w H} {e₁ e₂ : Sym2 (Fin n)}
    (c : Compatible w F.base A β k hn hc a₀)
    (cut : a₀.cut = none)
    (gr : Seeds.Grown w F.base A β η k (labels hn hc) J (graphOf a₀))



open VelocityTest (Row Two)
lemma Row_large (row : Row w.p ρ h) : Scales.maximum w < h ∧ w.p.nu < h := by
  have g := row.floor
  rw [LocalTestParams.a_eq] at g
  constructor <;> linarith only [g,row.low,w.p.hnu_lt,w.p.hnu_pos,
    show Scales.maximum w ≤ w.p.nu/10^8 from Scales.first_upper w 0 0]

lemma large (np : 1 ≤ B.N) (row : Row w.p ρ h) (floor : B.N^(-(1/3:ℝ)) ≤ Q) :
    B.N^(3/10:ℝ) ≤ B.N^(1-ρ) * Q^2 := by
  have n₁ : 0 < B.N := B.hN
  have q := pow_le_pow_left₀ (Real.rpow_nonneg n₁.le _) floor 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q (Real.rpow_nonneg n₁.le (1-ρ)))
  rw [←Real.rpow_mul_natCast n₁.le,←Real.rpow_add n₁]
  apply Real.rpow_le_rpow_of_exponent_le np
  push_cast
  linarith [row.high]

def HighPair (_F : FlowData a T) (A : Graph.Settings) (e f : LocalEdge B) (h : ℝ) :=
  B.N^h ≤ Marks.weight e T A.Tbar A.A ∧ B.N^h ≤ Marks.weight f T A.Tbar A.A ∧
    (B.N^(3/10:ℝ) ≤ Marks.weight e T A.Tbar A.A ∨
     B.N^(3/10:ℝ) ≤ Marks.weight f T A.Tbar A.A)

lemma Pair.high (np : 1 ≤ B.N) (row : Row w.p ρ h) (hit : Pair F w A e f ρ h) :
    HighPair F A e f h := by
  obtain ⟨_,Q,v,u⟩ := hit
  have y := large np row v.1
  have c := Real.rpow_le_rpow_of_exponent_le np (by linarith [row.cap] : h ≤ 3/10)
  rcases u with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a,c.trans (y.trans b),.inr (y.trans b)⟩
  exact ⟨c.trans (y.trans a),b,.inl (y.trans a)⟩

include tr

theorem raw_seed (k : ℕ) (row : Row w.p ρ h) (hit : Pair F w A e f ρ h) :
    ∃ J : Full n, Reduction.Seed n (Graph.sums F.base A (labels hn hc) B.t₁) k J ∧
      name e ∈ J.edgeSet ∧ name f ∈ J.edgeSet ∧
      Reduction.loss n (Flight.adjusted F A (labels hn hc)) J ≤ 0 := by
  have nn : 1 ≤ B.N := by linarith [tr.setup.n₃]
  have both := hit.high nn row
  have p := Real.one_le_rpow nn row.hp.le
  exact seed tr k hit.1 le_rfl (by norm_num) (by simpa using p.trans both.1)
    (by simpa using p.trans both.2.1) (.inl (p.trans both.1))

theorem test_edges (row : Row w.p ρ h) (hit : Pair F w A e f ρ h) (small : 100*A.ψ < h)
    (u : name e ∈ J.edgeSet) (v : name f ∈ J.edgeSet) :
    Two J (Graph.sums F.base A (labels hn hc) B.t₁) ((n:ℝ)^h) ∧
    ∃ l ∈ J.edgeSet, ¬Marks.marked F.base A.ψ (labels hn hc l) ∧
      (n:ℝ)^(3/10:ℝ) ≤ Graph.values F.base A (labels hn hc) l := by
  have nn : 1 < B.N := by linarith [tr.setup.n₃]
  obtain ⟨p,q,z⟩ := hit.high nn.le row
  have s := Real.rpow_lt_rpow_of_exponent_lt nn small
  have left : ¬Marks.marked F.base A.ψ e :=
    fun m => (s.trans_le q).not_ge ((tr.past.tests.marked_bound m).2 _ hit.1)
  have right : ¬Marks.marked F.base A.ψ f := by
    have t := hit.1
    have rev : f.Adj e := by unfold LocalEdge.Adj at t ⊢;grind
    exact fun m => (s.trans_le p).not_ge ((tr.past.tests.marked_bound m).2 _ rev)
  rw [tr.setup.size,←own F A hn hc e] at p
  rw [tr.setup.size,←own F A hn hc f] at q
  rw [tr.setup.size,←own F A hn hc e,←own F A hn hc f] at z
  refine ⟨⟨_,u,_,v,name_ne hn hc hit.1,p.trans (Incidence.physical tr _),
    q.trans (Incidence.physical tr _)⟩,?_⟩
  rcases z with z|z
  · exact ⟨_,u,by rw [name,labels_inverse];exact left,z⟩
  exact ⟨_,v,by rw [name,labels_inverse];exact right,z⟩

end
end CoulombR12.Binned
