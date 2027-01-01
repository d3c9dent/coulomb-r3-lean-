import CoulombR12.Returns.Persistence

/-! The dated pin supplies a second visit over time comparable to p/Q. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.DatedPin
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open Returns Returns.Chart Returns.Overlap
variable {T R d p Q B c η : ℝ} {P : Density T} {K : Set PhasePoint}
    {W : Weights} {μ : Measure PhasePoint} {n : ℕ}

def domain (T R : ℝ) : Set Seed :=
  (Icc 0 T ×ˢ ball 0 R) ×ˢ (ball 0 R ×ˢ ball 0 R)

theorem restrict_domain (T R : ℝ) : seeds T R = volume.restrict (domain T R) := by
  unfold seeds launches pairs times velocities
  rw [Measure.prod_restrict,Measure.prod_restrict,Measure.prod_restrict]
  rfl

def init (P : Density T) (z : Seed) : Twin := (pre P z.1 z.2.1,pre P z.1 z.2.2)

def visit (P : Density T) (K : Set PhasePoint) (R d p Q : ℝ) : Set Seed :=
  {z ∈ domain T R | (init P z).1 ∈ K ∧ (init P z).2 ∈ K ∧
    (∀ r ∈ Icc 0 T, dist (P.move 0 r (init P z).1).2 (P.move 0 r (init P z).2).2 ≤ Q) ∧
    ∃ t ∈ Icc 0 T, d ≤ |t-z.1.1| ∧ gap P 0 0 (init P z) t ≤ p}

theorem volume_visit (P : Density T) (K : Set PhasePoint) (R d p Q : ℝ) :
    volume (visit P K R d p Q) = seeds T R (visit P K R d p Q) := by
  rw [restrict_domain,Measure.restrict_apply' (show MeasurableSet (domain T R) from
    (measurableSet_Icc.prod measurableSet_ball).prod (measurableSet_ball.prod measurableSet_ball)),
    inter_eq_left.mpr (show visit P K R d p Q ⊆ domain T R from fun _ e => e.1)]

theorem common_zero (m : MeasurableSet K) {z : Seed} {u : ℝ}
    (hs : z.1.1 ∈ Icc 0 T) (hu : u ∈ Icc 0 T)
    (hx : (init P z).1 ∈ K) (hy : (init P z).2 ∈ K)
    (e : gap P 0 0 (init P z) u ≤ p) :
    observe z u ∈ common (flight P 0 (Offset.zero le_rfl) m)
      (flight P 0 (Offset.zero le_rfl) m) p := by
  have h₀ := left_mem_Icc.mpr (hs.1.trans hs.2)
  change dist (P.move z.1.1 u (z.1.2+0,z.2.1)).1 (P.move z.1.1 u (z.1.2+0,z.2.2)).1 ≤ p ∧
    P.move z.1.1 0 (z.1.2+0,z.2.1) ∈ K ∧ P.move z.1.1 0 (z.1.2+0,z.2.2) ∈ K
  rw [add_zero]
  unfold gap init pre at e
  simp only [Force.zero_go,P.move_comp hs h₀ hu] at e
  exact ⟨e,hx,hy⟩

theorem length (m : MeasurableSet K) (hd : 0 < d) (hp : 0 < p)
    (u : p ≤ Q) (P : Density T) (R : ℝ) :
    min (d/(4*1)) 1 * p / Q * (seeds T R).real (visit P K R d p Q) ≤
      (tests T R (d/2)).real (common (flight P 0 (Offset.zero le_rfl) m)
        (flight P 0 (Offset.zero le_rfl) m) (2*p)) := by
  obtain ⟨a,b,c⟩ := persistence_window (hp.trans_le u) hp (u.trans_eq (one_mul Q).symm) hd one_pos
  apply duration_bound (common_meas ..) a.le
  rintro z ⟨hz,hx,hy,v,t,ht,lag,h⟩
  obtain ⟨r,s,hr,hs,g,f⟩ := inward_interval hz.1.1 ht lag (b.trans (by linarith))
  refine ⟨r,s,hr,hs,g,?_⟩
  intro i hi
  have ii := Icc_subset_Icc hr hs hi
  refine ⟨(f i hi).1,common_zero m hz.1.1 ii hx hy ?_⟩
  apply (gap_move P 0 0 (init P z) ht ii v).trans
  rw [two_mul]
  exact add_le_add h ((mul_le_mul_of_nonneg_left (f i hi).2 (hp.le.trans u)).trans c)

end
end CoulombR12.DatedPin
