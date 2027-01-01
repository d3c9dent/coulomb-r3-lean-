import CoulombR12.Restore.Side

/-! Synchronized chords within the retained region. Extend displacement by zero away from the region. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Restore
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v


open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open SimpleGraph Sync Reduction.Blocks Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
open CoulombR12.Passages.Graph (flags)
open Coordinates.Range (Scene Order Branch)
variable {n k b r i j : ℕ} {a σ D Z d M K ε N β : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {t : Pins.Times n} {c : Scene H} {o : Bool}
    {U : Set (Sym2 (Fin n))} {Y₀ : Set (Sym2 H.verts)} {J : Pins.Request n}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0}
    {F : FlowData a σ} {ρ : H.verts → ℝ}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section4.Marginal (Free)
variable {cal₀ : Calibration F.base} {z₀ : Monitor.Targets} {x₀ : Free n}
    {q : Order H} {m : Coordinates.Range.Mode H} {q₀ : Branch H}

open Restoration (R Rp row in_row self_out count_row Live activeTime Pinned Held Stays
  by_moment by_mass mild unitCost drag chord_cost err kick single dy dw distE)
variable {η v C Y s u : ℝ} {x y z : H.verts} {I : Finset (Sym2 H.verts)}

open Restoration (dx kick_cont kick_le small_norm)
open PinMoment (pathIntegral)
variable {V : Set H.verts} {L : ℝ}

lemma within_chord (T : Twin P Q) (a : 0 ≤ Y) (h : keeps P Q V Y)
    (i : x ∈ V) (j : y ∈ V)
    (m : H.Adj x y) {I : Finset (Sym2 H.verts)}
    (l : loopSet H.coe I) (mem : s(x,y) ∈ I) (t : Pins.Times n)
    (pin0 : ∀ p q : H.verts, s(p,q) ∈ I.erase s(x,y) →
      (p ∈ V ↔ q ∈ V) ∧ (p ∈ V → pin (t s(p.val,q.val)) ∈ common P Q ∧ dy P Q p.val q.val (pin (t s(p.val,q.val))) = 0))
    (amt : pathIntegral t H T.size T.l.one T.r.one I s(x,y) ≤ drag v n) :
    mild P Q x.val y.val η v Y := by
  let W := I.erase s(x,y)
  let τ := fun f => pin (t (embedEdge H f))
  let K := T.K s(x.val,y.val)
  let w := fun r => ∑ f ∈ W, |r-τ f| * K r
  have k : ContinuousOn K (common P Q) := K_cont T _
  have gi : IntegrableOn w (common P Q) := by
    have wc : ContinuousOn w (common P Q) := by
      unfold w
      apply continuousOn_finsetSum
      intro i _
      exact (continuousOn_id.sub continuousOn_const).abs.mul k
    exact wc.integrableOn_compact isCompact_Icc
  have q : 2*Y * (∫ r in common P Q, w r) ≤ 8*Y*drag v n := by
    change (∫ r in common P Q, w r) ≤ drag v n at amt
    have dn : 0 ≤ drag v n := by unfold drag; positivity
    linarith only [mul_le_mul_of_nonneg_left amt a,mul_nonneg a dn]
  rw [← integral_const_mul] at q
  refine small_norm (x:=x) (y:=y) T a (le_trans ?_ q)
  apply setIntegral_mono_on ((kick_cont T _ _).norm.integrableOn_compact isCompact_Icc)
    (gi.const_mul _) measurableSet_Icc
  intro u hu
  have r : ‖dy P Q x.val y.val u‖ ≤ ∑ f ∈ W, 2*Y*|u-τ f| := by
    let z (p : H.verts) := if p ∈ V then dx P Q p.val u else 0
    have d (p q : H.verts) (e : s(p,q) ∈ I.erase s(x,y)) :
        ‖z p-z q‖ ≤ 2*Y*|u-τ s(p,q)| := by
      obtain ⟨b,g⟩ := pin0 p q e
      by_cases l : p ∈ V
      · have m := b.mp l
        simp only [z,ite_eq_left l,ite_eq_left m]
        exact (h p l).pin T (h q m) (g l).1 (g l).2 hu
      simp only [z,ite_eq_right l,ite_eq_right (mt b.mpr l),sub_zero,norm_zero]
      positivity
    have b := loop_sum l mem z (fun f => 2*Y*|u-τ f|) (fun _ => by positivity)
      (fun p q e => d p q (by simpa using e))
    simp only [z,ite_eq_left i,ite_eq_left j] at b
    exact b.trans_eq (Finset.sum_congr (by ext; simp [W]) (fun _ _ => rfl))
  apply (kick_le T m.ne hu).trans
  apply (mul_le_mul_of_nonneg_left r (K_nonneg T _ hu)).trans
  unfold w
  rw [Finset.mul_sum,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => by unfold K; ring)

end
end CoulombR12.Restore
