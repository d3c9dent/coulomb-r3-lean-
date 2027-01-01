import CoulombR12.Fan.Record

/-! Long time differences use the observed launch curve and a target extending the second path. All registered dates stay in the shorter prefix. -/
open Set MeasureTheory Filter Function
open scoped BigOperators Classical ENNReal NNReal Topology Interval
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Fan
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 80000


variable {n k : ℕ} {B : IntervalBackground} {s t b u R a T N p d q r L D A : ℝ}
  {X Y Z : ℝ → PhasePoint} {x y z : PhasePoint} {U J : Set PhasePoint}

open Metric Returns
open scoped Initial
variable {c δ ℓ h M : ℝ}

open CoulombR3.Section2.Background Exceptional
variable {F : FlowData a T} {K K' : Set PhasePoint} {X₀ Z₀ : Curve} {m : ℕ}
attribute [local irreducible] Density.move

lemma eval_free (F : FlowData a T) (ht : t ∈ Icc 0 T) (z : PhasePoint) :
    free F.extended z t = F.toDensity.move 0 t z := Initial.reference F ht z

structure Launch (F : FlowData a T) (J : Set PhasePoint) (s p R d A : ℝ)
    (X Z : ℝ → PhasePoint) : Prop where
  evidence : ∃ (X₀ Z₀ : Curve) (K : Set PhasePoint) (L D q : ℝ) (m : ℕ),
    LaunchTest.Range K L ∧ LaunchTest.buffer J K (growth F.toDensity*(2*(swept R*p))) ∧
    growth F.toDensity*(2*(swept R*p))+p ≤ q ∧
    (∀ t ∈ Icc 0 s, dist (X t).1 (X₀ t) ≤ p) ∧
    (∀ t ∈ Icc 0 s, (Z t).1 = Z₀ t) ∧ Z₀ ∈ good F.toDensity D q m ∧
    LaunchTest.test F.toDensity K L (d/2) D m q X₀ s ≤ A

theorem remote (hs : s ∈ Icc 0 T) (hR : F.extended.C0+F.extended.Emax ≤ R)
    (hb : 0 < b) (hx : Track s b R X) (pp : 0 < p) (small : p ≤ d/4)
    (w : Launch F J s p R d A X Z)
    (i : ∀ y ∈ U, supported F.extended y ∧ y ∈ J ∧ ∃ t ∈ Icc 0 s, ∃ u ∈ Icc 0 s,
      d ≤ |u-t| ∧ aim X F.extended p y t ∧ aim Z F.extended p y u) :
    (Initial.law F.extended).real U ≤ remoteCoeff F.extended R * p^2 * A := by
  obtain ⟨X₀,Z₀,K,L,D,q,m,wx,buf,pq,x,z,v,c⟩ := w.evidence
  have rn : 0 ≤ R := by linarith [F.extended.hC0,F.extended.hEmax]
  refine record F.toDensity F.extended rn pp wx v c ?_
  intro y hy
  obtain ⟨a,l,t,ht,u,hu,r,g,h⟩ := i y hy
  have y₀ := movable (B:=F.extended) hs hb hR a
  obtain ⟨j,k,j₀,k₀,len,b₀⟩ := inward_interval hu ht (by rwa [abs_sub_comm] : d ≤ |t-u|)
    (show p ≤ d/2 by linarith)
  refine ⟨Icc j k,?_,?_⟩
  · rw [Real.volume_real_Icc]
    exact len.trans (le_max_left ..)
  intro e he
  have es := Icc_subset_Icc j₀ k₀ he
  have et := Icc_subset_Icc le_rfl hs.2 es
  have ut := Icc_subset_Icc le_rfl hs.2 hu
  have aa := persist hx y₀ rn ht es (b₀ e he).2 g
  rw [eval_free F et] at aa
  have ae : dist (F.toDensity.move 0 e y).1 (X₀ e) ≤ 2*(swept R*p) :=
    (dist_triangle _ (X e).1 _).trans ((add_le_add aa (x e es)).trans
      (by unfold swept; nlinarith))
  refine ⟨ae,et,es.2,LaunchTest.contact_transfer et ae buf pq ?_⟩
  refine ⟨u,ut,ut,?_,by rw [abs_sub_comm]; exact (b₀ e he).1,?_⟩
  · change F.toDensity.move e 0 (F.toDensity.move 0 e y) ∈ J
    rw [F.toDensity.inverse_move F.origin et]
    exact l
  change dist (F.toDensity.move e u (F.toDensity.move 0 e y)).1 (Z₀ u) ≤ p
  rw [F.toDensity.move_comp F.origin et ut,←eval_free F ut,←z u hu]
  exact h

end
end CoulombR12.Fan
