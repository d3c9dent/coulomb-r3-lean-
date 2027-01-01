import CoulombR12.Launch.Prefix

/-! Prefix transfer. A witness history can depend on both integration
variables. The admitted launch times lie in a single maximal passing
prefix for the fixed comparison curve. -/
open Set Filter MeasureTheory Function Metric
open scoped Classical Topology NNReal ENNReal ContDiff Interval BigOperators RealInnerProductSpace
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2 CoulombR3.Section2.Background
namespace CoulombR12
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 80000

namespace LaunchTest
open Returns Exceptional
variable {T R s t u a d p q r A c η δ L C D b : ℝ} {P : Density T} {K K' : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {Z X Y : Curve} {n m : ℕ} {z : PhasePoint}
attribute [local irreducible] Density.move


def buffer (K K' : Set PhasePoint) (r : ℝ) : Prop :=
  ∀ z ∈ K, ∀ w, dist w z ≤ r → w ∈ K'

lemma layers (S : Threshold W μ) (f : PhasePoint → ℝ) (N i : ℕ)
    (c : ℝ) : buffer (S.layer f N c i) (S.layer f N c (i+1)) (c*S.s N) :=
  fun _ hz _ hw => S.next_layer hz hw

theorem contact_transfer {x y v : R3} (ha : a ∈ Icc 0 T)
    (h : dist x y ≤ r) (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q)
    (z : v ∈ contacts P K (a,x) Z d p (Icc 0 T)) :
    v ∈ contacts P K' (a,y) Z d q (Icc 0 T) := by
  have e (u) (hu : u ∈ Icc 0 T) :
      dist (P.move a u (y,v)) (P.move a u (x,v)) ≤ growth P*r := by
    have g : dist ((y,v):PhasePoint) (x,v) ≤ r := by simpa [Prod.dist_eq,dist_comm] using h
    exact ((P.move_lipschitz ha hu).dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left g (growth_pos P).le)
  obtain ⟨t,ht,u,f,i,j⟩ := z
  refine ⟨t,ht,u,k _ f _ (e 0 (left_mem_Icc.mpr (ha.1.trans ha.2))),i,?_⟩
  exact (dist_triangle _ (pos P ((a,x),t) v) _).trans
    ((add_le_add ((le_max_left _ _).trans (e t ht)) j).trans b)

theorem transfer (h : ∀ a ∈ Icc 0 s, dist (X a) (Y a) ≤ r)
    (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q) :
    event P K d p s X Z ⊆ event P K' d q s Y Z :=
  fun _ e => ⟨e.1,e.2.1,contact_transfer e.1 (h _ ⟨e.1.1,e.2.1⟩) k b e.2.2⟩

theorem test_transfer (h : ∀ a ∈ Icc 0 s, dist (X a) (Y a) ≤ r)
    (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q)
    (dn : 0 ≤ D) (rn : 0 ≤ r) (pn : 0 ≤ p) :
    test P K L d D n p X s ≤ test P K' L d D n q Y s := by
  have pq : p ≤ q := le_trans (le_add_of_nonneg_left (mul_nonneg (growth_pos P).le rn)) b
  exact test_le nn fun Z z => (measureReal_mono (μ:=law P L) (transfer (Z:=Z) (d:=d) h k b)).trans
    (reg_le (good_mono P dn pn pq n z))

def passing (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ)
    (X : Curve) (A : ℝ) := {t ∈ Icc 0 T | test P K L d D n p X t ≤ A}

def last (P : Density T) (K : Set PhasePoint) (L d D : ℝ) (n : ℕ) (p : ℝ)
    (X : Curve) (A : ℝ) := sSup (passing P K L d D n p X A)

theorem last_spec (tn : 0 ≤ T) (an : 0 ≤ A) :
    last P K L d D n p X A ∈ passing P K L d D n p X A := by
  have i : (0:ℝ) ∈ passing P K L d D n p X A :=
    ⟨left_mem_Icc.mpr tn,by rw [initial]; exact an⟩
  have c : IsClosed (passing P K L d D n p X A) :=
    isClosed_Icc.inter (isClosed_le (continuous ..) continuous_const)
  exact c.csSup_mem ⟨_,i⟩ ⟨T,fun _ h => h.1.2⟩

theorem le_last (h : s ∈ passing P K L d D n p X A) : s ≤ last P K L d D n p X A :=
  le_csSup ⟨T,fun _ m => m.1.2⟩ h

theorem projected (tn : 0 ≤ T) (dn : 0 ≤ D) (an : 0 ≤ A) (pn : 0 ≤ p) (rn : 0 ≤ r)
    (k : buffer K K' (growth P*r)) (b : growth P*r+p ≤ q)
    (z : Z ∈ good P D p n) (X : Curve) {E : Set Launch}
    (h : ∀ e ∈ E, ∃ Y : Curve, ∃ s ∈ Icc 0 T, e ∈ event P K d p s X Z ∧
      (∀ a ∈ Icc 0 s, dist (X a) (Y a) ≤ r) ∧ test P K' L d D n q Y s ≤ A) :
    (law P L).real E ≤ A := by
  have f := last_spec (P:=P) (K:=K) (L:=L) (d:=d) (D:=D) (n:=n) (p:=p)
    (X:=X) tn an
  apply le_trans _ ((reg_le z).trans f.2)
  refine measureReal_mono ?_
  intro e t
  obtain ⟨Y,s,hs,u,v,w⟩ := h e t
  have i : s ∈ passing P K L d D n p X A :=
    ⟨hs,(test_transfer v k b dn rn pn).trans w⟩
  exact ⟨u.1,u.2.1.trans (le_last i),u.2.2⟩

end LaunchTest
end
end CoulombR12
