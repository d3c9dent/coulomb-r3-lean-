import CoulombR12.Binned.Alarm

/-! A two-edge seed pays only its one possible negative contribution, plus the actual growth loss. -/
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



section

lemma own (F : FlowData a T) (A : Graph.Settings) (hn : 3 ≤ n) (hc : B.cls = fun _ => 0)
    (e : LocalEdge B) : Graph.values F.base A (labels hn hc) (name e) =
      Marks.weight e T A.Tbar A.A := by
  rw [Graph.values,name,labels_inverse];rfl

lemma two_debt {g : Sym2 (Fin n) → ℝ} (nn : 1 < (n:ℝ))
    (pair : Reduction.edges J = {e₁,e₂}) (dp : 0 ≤ δ)
    (p : (n:ℝ)^(-δ) ≤ g e₁) (u : (n:ℝ)^(-δ) ≤ g e₂)
    (big : 1 ≤ g e₁ ∨ 1 ≤ g e₂) : Reduction.loss n g J ≤ δ := by
  have l : ((Reduction.edges J).filter fun x => g x < 1).card ≤ 1 := by
    rw [pair]
    rcases big with h|h
    · exact le_trans (Finset.card_le_card (show _ ⊆ ({e₂} : Finset _) from by
        intro i hi; simp at hi ⊢; grind)) (by simp)
    exact le_trans (Finset.card_le_card (show _ ⊆ ({e₁} : Finset _) from by
      intro i hi; simp at hi ⊢; grind)) (by simp)
  simpa [Reduction.loss] using sparse_loss nn dp (Reduction.edges J) (w:=g)
    (fun i hi => by rw [pair] at hi; simp at hi; grind) l

include tr in
theorem seed (k : ℕ) (adj : e.Adj f) (dp : 0 ≤ δ) (du : δ ≤ 6/5)
    (p : B.N^(-δ) ≤ Marks.weight e T A.Tbar A.A)
    (u : B.N^(-δ) ≤ Marks.weight f T A.Tbar A.A)
    (big : 1 ≤ Marks.weight e T A.Tbar A.A ∨ 1 ≤ Marks.weight f T A.Tbar A.A) :
    ∃ J : Full n, Reduction.Seed n (Graph.sums F.base A (labels hn hc) B.t₁) k J ∧
      name e ∈ J.edgeSet ∧ name f ∈ J.edgeSet ∧
      Reduction.loss n (Flight.adjusted F A (labels hn hc)) J ≤ δ := by
  obtain ⟨J,c,pair⟩ := local_graph e f adj
  have z : Reduction.edges J = {name e,name f} := pair
  have nn : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [tr.setup.size,←own F A hn hc e] at p
  rw [tr.setup.size,←own F A hn hc f] at u
  rw [←own F A hn hc e,←own F A hn hc f] at big
  have top (g : Sym2 (Fin n) → ℝ) (l : ∀ i, Graph.values F.base A (labels hn hc) i ≤ g i) :=
    two_debt nn z dp (p.trans (l _)) (u.trans (l _))
      (big.imp (fun a => a.trans (l _)) (fun a => a.trans (l _)))
  refine ⟨J,⟨c,fun i _ => tr.setup.toSetup.total_pos _ _ _ ⟨tr.pos.le,le_rfl⟩,?_,
    (top _ (Incidence.physical tr)).trans du⟩,?_,?_,top _ (fun i => (Flight.along tr i).1)⟩
  · rw [←card_edges,z];exact (Finset.card_insert_le ..).trans (by simp)
  · apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
    change name e ∈ Reduction.edges J
    rw [z];simp
  apply (Set.Finite.mem_toFinset (Set.toFinite _)).mp
  change name f ∈ Reduction.edges J
  rw [z];simp

def extra (w : Coordinates.Range) := 400*((w.g:ℝ)+1)^3*w.α

open Flight (adjusted grown)

include tr caps ep in
theorem debt (q : Seeds.Grown w F.base A β η k (labels hn hc) J J₀)
    (l₁ : Reduction.loss n (adjusted F A (labels hn hc)) J ≤ δ) :
    Reduction.loss n (adjusted F A (labels hn hc)) J₀ ≤ δ + extra w := by
  have sub := mono_edges q.done.2.2.1
  have l₂ : ∑ j ∈ Reduction.edges J₀ \ Reduction.edges J,
      negContrib n (adjusted F A (labels hn hc)) j ≤ 400*((w.g:ℝ)+1)^3*w.α := by
    refine le_trans (le_of_eq (Finset.sum_congr (g:=negContrib n
      (Graph.sums F.base A (labels hn hc) B.t₁)) rfl (fun j u => ?_))) ?_
    · obtain ⟨m,y⟩ := Finset.mem_sdiff.mp u
      rw [negContrib,negContrib,grown tr q caps ep _ ((Set.Finite.mem_toFinset _).mp m)
        (fun v => y ((Set.Finite.mem_toFinset _).mpr v))]
    rw [Finset.sum_sdiff_eq_sub sub,sub_le_iff_le_add',←Reduction.loss,←Reduction.loss]
    exact q.done.2.2.2.2.2
  rw [Finset.sum_sdiff_eq_sub sub,sub_le_iff_le_add',←Reduction.loss,←Reduction.loss] at l₂
  exact l₂.trans (add_le_add_left l₁ _)


end

end
end CoulombR12.Binned
