import CoulombR12.PairKernel.Tight

/-! For a common third particle one and the same tested side has both the gain and the fast speed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PairKernel
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates
open Passages Passages.Angles
open CoulombR3.Section3.TwoChords
open TwoChords.Residence (Test Shell equivalent base thin thick reserve shellC)
open TreeVolume (actual)
open CoulombR3.Section4.Marginal (Free)
open Restoration (R Rp)
open VelocityTest (name)
open Residence (same_at)
open Fan (absorb)
variable {n : ℕ} {a M D Z σ η χ μ β s t p q K E Y₀ C H N δ u r V W : ℝ}
    {P : GroupSystem n} {i j l : Fin n} {e f g : LocalEdge P}
    {A : Graph.Settings} {F : FlowData a σ} {w : Coordinates.Range}
    {cal : Calibration F.base} {Λ : Finset ℝ}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {x : Free n} {w₀ : Monitor.Targets}
    {X Y : ℝ → PhasePoint} {S : Set (Fin n)} {o : Option (LocalEdge P)}
open CoulombR12.Tree (μ₀ μ₁ ι₀)
open Section2.Sync
variable {B : VlasovBackground}
variable {U : Calibration B}
variable (ok : Room w U A K μ P.N) (h : Facts B w A U P)
open VelocityTest Reduction
variable {k : ℕ} {G : Full n}

def Paid (μ N C Q p q : ℝ) := base μ N ≤ p*q ∧ Q ≤ C*q

namespace Site
variable (y : Site w U A (size B w) μ S o)
    (c : Rates w U (size B w) E C)
include y

lemma pay (x : i ∈ S) (a : j ∈ S) (m : name e = s(i,j))
    (ok : Ordinary B A o e) (t : Dyadic e p q) :
    base μ P.N ≤ p*q := by
  have fo := Residence.touch m x a
  have z := y.isolate fo ok.1 (fun g e' ad => .inl (ok.2 g e' ad))
  exact (aligned y.room y.facts (y.edge e (.inl fo.1) ok.1) z (mark y.facts t)).2

include c in
lemma quick (x : i ∈ S) (a : j ∈ S) (w₁ : name e = s(i,j)) (m : some e ≠ o)
    (t : Dyadic e p q) (v : o = some g) (uq : H ≤ 2*g.initialScale) (l : Fast B w e g) :
    Paid μ P.N C H p q := by
  have fo := Residence.touch w₁ x a
  have z := y.isolate fo m (fun g' e' _ => Or.inr
    (by rw [←Option.some.inj (v.symm.trans e')];exact l))
  have lt := y.edge e (.inl fo.1) m
  obtain ⟨r₁,pay⟩ := aligned y.room y.facts lt z (mark y.facts t)
  have k : 0 ≤ 4*raw B w := by linarith [one B w]
  refine ⟨pay,le_trans ?_ (mul_le_mul_of_nonneg_right c.quick r₁.qp.le)⟩
  unfold Fast at l
  linarith only [uq,l,mul_le_mul_of_nonneg_left r₁.right k]

include c in
lemma around (x : i ∈ S) (a : j ∈ S) (d : l ∈ S) (w₁ : name e = s(i,j)) (m : some e ≠ o)
    (t : Dyadic e p q) (w₂ : name f = s(j,l)) (m' : some f ≠ o)
    (t' : Dyadic f u r) (v₀ : o = some g) (gi : name g = s(i,l))
    (uq : H ≤ 2*g.initialScale) :
    Paid μ P.N C H p q ∨ Paid μ P.N C H u r := by
  have b := triangle y.facts (Residence.distinct w₁) (Residence.distinct w₂)
    (y.phase x (Residence.distinct gi))
  rw [←Residence.reading gi,←Residence.reading w₁,←Residence.reading w₂] at b
  exact b.imp (y.quick c x a w₁ m t v₀ uq) (y.quick c a d w₂ m' t' v₀ uq)

include c in
lemma shared (x : i ∈ S) (a : j ∈ S) (b : l ∈ S)
    (w₁ : name e = s(i,j)) (t : Dyadic e p q) (w₂ : name f = s(i,l)) (t' : Dyadic f u r)
    (ne : j ≠ l) (m : some e ≠ o) (m' : some f ≠ o)
    (d : ∀ g, o = some g → i ≠ g.left ∧ i ≠ g.right) :
    base μ P.N ≤ p*q ∨ base μ P.N ≤ u*r := by
  by_cases h₁ : Ordinary B A o e
  · exact .inl (y.pay x a w₁ h₁ t)
  by_cases h₂ : Ordinary B A o f
  · exact .inr (y.pay x b w₂ h₂ t')
  unfold Ordinary at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨g,v,ad,_⟩ := h₁ m
  obtain ⟨g',v',ad',_⟩ := h₂ m'
  have eq := Option.some.inj (v'.symm.trans v)
  subst g'
  have ds := d _ v
  have gj : j = g.left ∨ j = g.right := by
    rcases same_at w₁ with ⟨p,q⟩|⟨p,q⟩ <;> unfold LocalEdge.Adj at ad <;> rw [p,q] at ad <;> tauto
  have gz : l = g.left ∨ l = g.right := by
    rcases same_at w₂ with ⟨p,q⟩|⟨p,q⟩ <;> unfold LocalEdge.Adj at ad' <;> rw [p,q] at ad' <;> tauto
  have atg : name g = s(j,l) := by
    rcases gj with p|p <;> rcases gz with q|q
    · exact (ne (p.trans q.symm)).elim
    · rw [p,q];rfl
    · rw [p,q,Sym2.eq_swap];rfl
    exact (ne (p.trans q.symm)).elim
  exact (y.around c a x b (w₁.trans Sym2.eq_swap) m t w₂ m' t' v atg le_rfl).imp
    (fun z => z.1) (fun z => z.1)
end Site

end
end CoulombR12.PairKernel
