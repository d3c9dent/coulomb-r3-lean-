import CoulombR12.PairKernel.Alignment

/-! Obtain the comparison tests directly from dyadic marks at the true dates. -/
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

/-- Spatial scales may be enlarged for a chord or a restored bridge.
Negative sampled dates retain the actual initial scales. -/
def Dyadic (e : LocalEdge P) (p q : ℝ) :=
  ∃ t ≤ P.t₁, P.r e.left e.right (max t 0) ≤ p ∧ e.hatQ t ≤ q ∧ q ≤ 2*e.hatQ t

def size (B : VlasovBackground) (w : Coordinates.Range) :=
  max 2 (raw B w)

lemma large (B : VlasovBackground) (w : Coordinates.Range) : 1 ≤ size B w :=
  (by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..)

include h in
lemma mark (z : Dyadic e p q) : Test P e.left e.right (size B w) p q := by
  obtain ⟨t,ht,v,a,d⟩ := z
  have f : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht h.start.2⟩
  rw [LocalEdge.hatQ,min_eq_right f.2] at a d
  have b := h.lower e.left e.right e.property.2.2 _ f
  have pp := (h.sep _ _ f).trans_le v
  have nq := (Real.rpow_pos_of_pos P.hN _).trans_le b
  have qp := nq.trans_le a
  have hr := h.raw_le _ _ e.property.2.2 _ f
  exact ⟨pp,qp,(b.trans a).trans (le_mul_of_one_le_left qp.le (large ..)),_,
    f,v.trans (le_mul_of_one_le_left pp.le (large ..)),
    d.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nq.le),
    hr.trans (mul_le_mul (le_max_right ..) a nq.le (zero_le_one.trans (large ..)))⟩

include h ok in
lemma at_scale (z : Dyadic e p q) (he : Light B A μ e) :
    reserve μ P.N ≤ p ∧ P.N^(-(1/3:ℝ)) ≤ q ∧ q ≤ 2 := by
  obtain ⟨t,ht,v,a,d⟩ := z
  have f : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht h.start.2⟩
  rw [LocalEdge.hatQ,min_eq_right f.2] at a d
  exact ⟨(radius ok h he f).trans v,(h.lower _ _ e.property.2.2 _ f).trans a,
    d.trans (mul_le_of_le_one_right (by norm_num) (min_le_left ..))⟩

end
end CoulombR12.PairKernel
