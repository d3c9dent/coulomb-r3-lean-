import CoulombR12.Pruning.Profile
import CoulombR12.Pruning.Trace

/-! R12, Proposition p:reduce. The prescribed edge may be any unmarked cyclic edge of the grown seed. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Pruning
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Passages Marks Graph Angles Individual Dates Extraction Sync Moments
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.FirstEquality (boundAt Gaps)
open CoulombR3.Section2.Reduction.Blocks (embedEdge)
open CoulombR3.Section3.PinMoment (edge)
open CoulombR3.Section4.Marginal (Free)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
    {F : FlowData a T} {x₀ : Free n} {w₀ : Monitor.Targets}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open CoulombR3.Section2.Reduction CoulombR3.Section2.Reduction.Blocks
variable {η : ℝ}

variable {X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m)}

def Reduced (B : VlasovBackground) (u : Settings) (r : Coordinates.Range)
    (b : ℝ) (k l : ℕ) (f : Sym2 (Fin n) → LocalEdge P)
    (X : ConnStampedSubgraph (⊤ : SimpleGraph (Fin n)) (Fin m)) :=
  let M := pairs B u r l f X.1.sub
  let w := sums B u f P.t₁
  let W := w ∘ embedEdge X.1.sub
  let Q := (Moments.clock B u ∘ f) ∘ embedEdge X.1.sub
  let G := X.1.sub.coe
  let low' := low r l P.N
  let high' := high r l P.N
  let γ := Scales.lo r l
  Matching M ∧
    (∃ L : List (Sym2 X.1.sub.verts), L.Nodup ∧ L.length < 2*r.g ∧
      M ≤ G.deleteEdges {e | e ∈ L} ∧ (G.deleteEdges {e | e ∈ L}).IsAcyclic ∧
      (restoreBridges G L).IsTree ∧ ∃ z, Assignment (G.deleteEdges {e | e ∈ L}) z ∧
        Sealed G M W Q P.N low' high' γ 0 L z) ∧
    ∀ (I : Full n) (J : G.Subgraph) (η : ℝ), η ≤ r.p.nu →
      Ended P.N η r.α b w r.g k I (J.map X.1.sub.hom) →
      (∀ e ∈ cyclicEdgesOutside (J.map X.1.sub.hom) X, P.N^(-(4*r.α)) ≤ w e) →
      ∀ (o : J.verts) (p : Option (Sym2 J.verts)),
      (∀ e, p = some e → e ∈ cyclic J.coe ∧
        ¬marked B u.ψ (f (embedEdge X.1.sub (embedEdge J e)))) →
      SeedResult G J o M W low' high' γ Q P.N r.g p

theorem proposition_reduce (s : Tests r b k) (hl : l ≤ r.g) (h : Graph.Setup P)
    (before : Before B P u.Tbar u.A u.ψ u.ε Λ) (room : 0 ≤ min u.κ (10*u.a))
    (lone : IsSingle B u P) (tiny : r.p.nu < u.ψ/10^8)
    (tree : Stop.Trees (sums B u (labels hn hc) P.t₁) k (P.N^(1+r.δ')))
    (cycles : Safe B r u (labels hn hc))
    (rk : stampedRank (flags B u.ψ (labels hn hc)) X.1 < r.g) :
    Reduced B u r b k l (labels hn hc) X := by
  unfold Reduced
  intro M w W Q G a' b' γ
  have np : 1 < P.N := by linarith [h.n₃]
  have c : G.Connected := (show X.1.sub.Connected from X.2).coe
  have rank : graphNullity G < r.g := small_rank X _ rk
  have inc : M ≤ G := sub
  have peak : Blocks.Peak G M W := peaks h before room lone r l X.1.sub hn hc
  have mt := peak_matching inc peak
  have hd := r.hd.trans r.hd'
  have prof := profile s hl h tiny tree cycles X.1.sub
  refine ⟨mt,?_,?_⟩
  · obtain ⟨L,q,nod,len,m,ac,t⟩ := scheduled_forest c inc W (protected_peak peak) none a' b' 0
    exact ⟨L,nod,by omega,m,ac,t,seal_plain inc mt np hd r.hu rank prof (by omega) q⟩
  intro I J η hu done present o p pr
  apply Explicit.free_bound c o M inc W a' b' np r.ha hd r.hu (transfer_seed J r.ha done) rank
    (fits s hl r.active).1 (transfer_present X J present) peak
    (β:=Scales.hi r l) (lam:=r.p.nu/2) _ _ _ p
  · intro e m
    exact ⟨(pr e m).1,free_unmarked (pr e m).2⟩
  · intro i hi
    have hj := valid r hi
    obtain ⟨bp,bu,eq,ab,_,q⟩ := prof i hi
    exact ⟨(Scales.bounds r l i).2.2.1,(s.floor l hl i hj).2,bp,bu,s.size l hl i hj,rfl,eq,ab,q⟩
  · intro e he
    have z : P.N^r.p.nu < W e := heavy h tiny l e he
    exact ⟨by rwa [show 2*(r.p.nu/2) = r.p.nu by ring],
      (Real.rpow_le_rpow_of_exponent_le np.le hu).trans_lt z⟩
  intro i _
  linarith only [(upper r l i).2]

end
end CoulombR12.Pruning
