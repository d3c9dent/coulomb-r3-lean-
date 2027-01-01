import CoulombR12.Fan.Atlas
import CoulombR12.Monitor.Reduction

/-! The launch class has a fixed coefficient and a fixed number of pieces. It contains both free characteristics and all usable directory representatives. -/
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

open Initial (ud ud_pos)

variable {ψ : ℝ}

variable {e : FanEndpointPair} {W : FanWalk n}

variable {w : Fin n → Fin n → ℝ} {hw : ∀ i j, w i j = w j i} {i j : Fin n}
  {walk : Fin m → FanWalk n} {y₀ : Sample n} {C : ℕ}


variable {P : GroupSystem n} {D₀ : ℝ}
open CoulombR12.Exceptional.Application

lemma enlarge {P : Density T} (g : D₀ ≤ D) (q : m ≤ k) (h : 0 ≤ p) :
    good P D₀ p m ⊆ good P D p k := by
  have c : curves D₀ ⊆ curves D := fun _ i =>
    ⟨fun t => (i.1 t).trans g,fun t s => (i.2 t s).trans
      (mul_le_mul_of_nonneg_right g dist_nonneg)⟩
  have r := mul_le_mul_of_nonneg_right g (Real.rpow_nonneg h (0.45:ℝ))
  rintro Z ⟨z,l,b,F,y⟩
  refine ⟨c z,l,b.trans q,F,y.time.trans r,y.dates,?_⟩
  intro j
  have t := y.approx j
  exact ⟨⟨closedBall_subset_closedBall g t.bounds.1,c t.bounds.2⟩,fun s f => (t.near s f).trans r,
    fun s f u v => (t.error s f u v).trans (mul_le_mul_of_nonneg_right r (abs_nonneg _))⟩

def rightOK (F : FlowData a T) (D : ℝ) (m n : ℕ) (s : ℝ)
    (Z : ℝ → PhasePoint) :=
  ∃ Z₀ ∈ good F.toDensity D (LaunchTest.fine n) m, ∀ t ∈ Icc 0 s, (Z t).1 = Z₀ t

structure TargetClass (F : FlowData a T) (L D : ℝ) (m : ℕ) : Prop where
  dn : 0 ≤ D
  free : ∀ n : ℕ, ∀ s ≤ T, ∀ z ∈ closedBall (0:PhasePoint) L,
    rightOK F D m n s (Fan.free F.extended z)
  net : ∀ n : ℕ, ∀ e, Net F.extended n e → rightOK F D m n e.time (right e)

theorem targets (F : FlowData a T) (L : ℝ) :
    ∃ D m, TargetClass F L D m := by
  let B := F.extended
  obtain ⟨D₀,k,g,w⟩ := representatives F.toDensity (bulkKStar β₀) B.hL0 zero_le_one B.C0 B.Emax
  let D := max D₀ (max (domainSize F.toDensity L) (domainSize F.toDensity (domainSize F.toDensity L)))
  have d := le_max_left D₀ (max (domainSize F.toDensity L)
    (domainSize F.toDensity (domainSize F.toDensity L)))
  have dn : 0 ≤ D := g.le.trans d
  refine ⟨D,max 1 k,dn,?_,?_⟩
  · intro n s st z hz
    refine ⟨_,Initial.independent_good F.toDensity F.origin.2 (mem_closedBall_zero_iff.mp hz)
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
      dn (by unfold LaunchTest.fine; positivity) (le_max_left ..),?_⟩
    exact fun _ ht => congrArg Prod.fst (eval_free F (Icc_subset_Icc le_rfl st ht) z)
  · rintro n e ⟨h,t,N,v,l,r,c,b,_,f,_⟩
    have o : e.group.J = Icc 0 e.time := by rw [GroupSystem.J,e.group.ht₀,v]
    have a : ∀ i, ∀ t ∈ e.group.J, e.group.F i t = selfField F.f t (e.group.x i t) := by
      intro i u hu
      rw [f i u]
      exact F.e_eq (Icc_subset_Icc le_rfl t.2 (o ▸ hu)) _
    obtain ⟨Z,hZ,q⟩ := w _ h e.group l b r c (v.le.trans t.2) a e.right
      (LaunchTest.fine n) (by rw [N]; exact le_rfl)
    refine ⟨Z,enlarge d (le_max_right ..) (by unfold LaunchTest.fine; positivity) hZ,?_⟩
    intro u hu
    simpa only [right,FanEndpointPair.clampedPhase,fanClamp_eq hu] using (q (o.symm ▸ hu)).symm

end
end CoulombR12.Fan
