import CoulombR12.PairKernel.Bounds

/-! The all-pairs and calibrated kernel costs, also controlling the relative speed on the entire witness interval. -/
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

variable (bf : Facts F.base w A cal P)
    (x₁ : Admit a P E μ i X) (x₂ : Admit a P E μ j Y)
    (c : Rates w cal K E C) (r₀ : Room w cal A K μ P.N)
include bf x₁ x₂ c r₀

lemma coarse (ij : i ≠ j) (eq : equivalent P i j) :
    Speed a P X Y C ∧ Tight a P μ X Y (C*P.N^(1/3:ℝ)) := by
  have pn := P.hN
  have z := r₀.below.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [bf.setup.n₃]) (by norm_num))
  have rp := zero_le_one.trans (one F.base w)
  constructor
  · intro t ht
    refine (near_bound bf x₁ x₂ ij ht).trans (le_trans ?_ c.basic)
    exact add_le_add (mul_le_of_le_one_right rp (min_le_left ..))
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (zero_le_one.trans c.first) z)
        (by norm_num))
  exact kernel_bound bf x₁ x₂ c ij eq (Real.rpow_pos_of_pos pn _)
    (bf.lower _ _ ij) (by rw [Real.rpow_neg pn.le,mul_assoc,mul_inv_cancel₀
      (Real.rpow_pos_of_pos pn _).ne',mul_one];exact c.crude)

lemma precise (r : name e = s(i,j)) (app : cal.Applies e) (al : Aligned cal K e q)
    (eq : equivalent P i j) : Strong a P μ X Y C q := by
  have qp := al.qp
  have cp := zero_lt_one.trans_le cal.cq
  have rp := zero_lt_one.trans_le (one F.base w)
  have lower := bf.lower e.left e.right e.property.2.2 0 bf.start
  have bd : thick μ P.N ≤ gain cal K*q := (r₀.below.trans lower).trans al.right
  have x := Residence.distinct r
  constructor
  · intro t ht
    have v : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 bf.start.2⟩
    have u := (same app r v).2.trans (mul_le_mul_of_nonneg_left al.right cp.le)
    refine (near_bound bf x₁ x₂ x ht).trans ((add_le_add (mul_le_mul_of_nonneg_left u rp.le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bd (zero_le_one.trans c.first))
        (by norm_num))).trans ?_)
    exact le_trans (by ring_nf;exact le_rfl) (mul_le_mul_of_nonneg_right c.smooth qp.le)
  have l := bf.pq e
  refine kernel_bound bf x₁ x₂ c x eq (div_pos l cp) (fun _ ht => (same app r ht).1) ?_
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  have f := mul_le_mul_of_nonneg_right c.direct l.le
  have u := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right al.left cp.le)
    (kp (Residence.shellC_pos F.base w.β) c.first).le
  exact u.trans (le_trans (by ring_nf;exact le_rfl) f)

end
end CoulombR12.PairKernel
