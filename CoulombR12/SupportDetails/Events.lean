import CoulombR12.SupportDetails.All

/-! Fixed neighbourhoods of the transported support. The encounter event is measured in the full outgoing velocities, with no threshold, phase density, or energy-shell measure. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1
namespace CoulombR12.SupportDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2 CoulombR3.Section2.Background CoulombR3.Section2.Background.Picard
open Statement Returns
open ElasticRank (pack)
variable {T a b p d R : ℝ} {P : Density T} {Q : Tower.First T}
    {x v w y : R3} {K : Set PhasePoint} {A : Seed}
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
attribute [local irreducible] Density.move

def neighborhood (Q : Tower.First T) (r : ℝ) := tube (tsupport (Q.f 0)) r

def inTube (Q : Tower.First T) (r a : ℝ) (x v : R3) :=
  phase Q a 0 (x,v) ∈ neighborhood Q r

def ordinary (Q : Tower.First T) (r p : ℝ) : Set Test := {z |
  let (a,x) := z.1.1
  let b := z.1.2
  let (v,w) := z.2
  a ∈ Icc 0 T ∧ b ∈ Icc 0 T ∧ inTube Q r a x v ∧ inTube Q r a x w ∧
    dist (phase Q a b (x,v)).1 (phase Q a b (x,w)).1 ≤ p}

def outgoing (Q : Tower.First T) (r R d p : ℝ) : Set Test := {z |
  let (a,x) := z.1.1
  let b := z.1.2
  let (u,u') := z.2
  a ∈ Icc 0 T ∧ b ∈ Icc 0 T ∧ d ≤ |b-a| ∧ ‖x‖ ≤ R ∧ ‖u‖ ≤ R ∧ ‖u'‖ ≤ R ∧
    (inTube Q r a x u ∨ (a ≤ b ∧ ∃ v w : R3, ‖v‖ ≤ R ∧ ‖w‖ ≤ R ∧
      inTube Q r a x v ∧ inTube Q r a x w ∧ v+w = u+u' ∧ ‖v-w‖ = ‖u-u'‖)) ∧
    dist (phase Q a b (x,u)).1 (phase Q a b (x,u')).1 ≤ p}

def returnSet (Q : Tower.First T) (r R d p : ℝ) : Set Seed :=
  {A | ∃ b : ℝ, observe A b ∈ outgoing Q r R d p}

theorem pullback (e : P.f = Q.f) (r : ℝ) (ha : a ∈ Icc 0 T)
    (h : inTube Q r a x v) : pre P (a,x) v ∈ neighborhood Q r := by
  unfold inTube at h
  rwa [phase_eq Q P e ha (left_mem_Icc.mpr (ha.1.trans ha.2))] at h

theorem simple (e : P.f = Q.f) (r p : ℝ) :
    ordinary Q r p ⊆ restricted P (neighborhood Q r) p := by
  rintro ⟨⟨⟨a,x⟩,b⟩,v,w⟩ ⟨ha,hb,hv,hw,close⟩
  change dist (phase Q a b (x,v)).1 (phase Q a b (x,w)).1 ≤ p at close
  rw [phase_eq Q P e ha hb] at close
  exact ⟨close,pullback e r ha hv,pullback e r ha hw⟩

theorem eligible (e : P.f = Q.f) (r R d p : ℝ) :
    outgoing Q r R d p ⊆ integrated P (neighborhood Q r) R d p := by
  rintro ⟨⟨⟨a,x⟩,b⟩,u,u'⟩ ⟨ha,hb,lag,xr,ur,u'r,good,close⟩
  have hu : (u,u') ∈ closedBall (0:Pair) R := mem_closedBall_zero_iff.mpr (max_le ur u'r)
  refine ⟨⟨⟨⟨ha,⟨mem_closedBall_zero_iff.mpr xr,hu⟩,hb⟩,?_⟩,lag⟩,?_⟩
  · rcases good with h|⟨l,v,w,hv,hw,i,j,p,q⟩
    · exact Or.inl (pullback e r ha h)
    exact Or.inr ⟨l,(v,w),mem_closedBall_zero_iff.mpr (max_le hv hw),⟨p,q⟩,
      pullback e r ha i,pullback e r ha j⟩
  change dist (phase Q a b (x,u)).1 (phase Q a b (x,u')).1 ≤ p at close
  rw [phase_eq Q P e ha hb,dist_eq_norm] at close
  exact close

theorem exists_date (e : P.f = Q.f) (r R d p : ℝ) :
    returnSet Q r R d p ⊆ visits P (neighborhood Q r) R d p := by
  rintro A ⟨b,h⟩
  exact ⟨b,eligible e r R d p h⟩

end
end CoulombR12.SupportDetails
