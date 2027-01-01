import CoulombR12.PairKernel.Separate

/-! Alignment of the marked and initial speed scales, with the product bound on the very same edge. -/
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

structure Aligned (U : Calibration B) (K : ℝ) (e : LocalEdge P) (q : ℝ) : Prop where
  qp : 0 < q
  left : q ≤ gain U K * e.initialScale
  right : e.initialScale ≤ gain U K * q

lemma same (app : U.Applies e) (m : name e = s(i,j)) (ht : t ∈ Icc 0 P.t₁) :
    e.initialScale/U.Cq ≤ P.qScale i j t ∧ P.qScale i j t ≤ U.Cq*e.initialScale := by
  obtain ⟨G,v,_,_,u,_⟩ := app
  have a := G.hq t ht
  rw [v,u] at a
  rcases same_at m with ⟨p,l⟩|⟨p,l⟩ <;> rw [p,l] at a
  · exact a
  rwa [P.qScale_symm] at a

lemma at_apex (k : 1 ≤ K) (qp : 0 < q) (a : e.initialScale ≤ q)
    (b : q ≤ 2*e.initialScale) : Aligned U K e q := by
  have l := gain_two U k
  refine ⟨qp,b.trans (mul_le_mul_of_nonneg_right l (by linarith)),?_⟩
  exact a.trans (le_mul_of_one_le_left qp.le (by linarith))

include ok h in
lemma aligned (he : Light B A μ e) (app : U.Applies e) (z : Test P e.left e.right K p q) :
    Aligned U K e q ∧ base μ P.N ≤ p*q := by
  obtain ⟨t,ht,sp,vq,rq⟩ := z.time
  have cp := zero_lt_one.trans_le U.cq
  have k₁ := zero_lt_one.trans_le ok.first
  have pq := h.pq e
  have q₀ := h.lower e.left e.right e.property.2.2 0 h.start
  have m := radial ok h he app
  have rad := same app (show name e = s(e.left,e.right) from rfl) ht
  obtain ⟨G,_⟩ := app
  have v : impact e ≤ P.r e.left e.right t := G.minimum t ht
  have u := h.sep e t ht
  have t₀ := Residence.strong_at P.hN u cp q₀
    (m.trans (mul_le_mul_of_nonneg_right v pq.le)) ok.cover rad.1
  have ph := Residence.strong P.hN u (P.qScale_pos_of_r_pos u) t₀ (min_le_right ..)
  have x : e.initialScale ≤ gain U K * q := by
    have g := (div_le_iff₀ cp).mp
      (rad.1.trans (ph.trans (mul_le_mul_of_nonneg_left rq (by norm_num))))
    unfold gain; exact g.trans_eq (by ring)
  have y : q ≤ gain U K * e.initialScale := by
    apply (vq.trans (mul_le_mul_of_nonneg_left rad.2 k₁.le)).trans
    unfold gain
    nlinarith only [mul_pos (mul_pos cp k₁) pq]
  refine ⟨⟨z.speed,y,x⟩,?_⟩
  have g := mul_le_mul (v.trans sp) x pq.le (mul_pos k₁ z.positive).le
  have g₁ : 0 < gain U K := by unfold gain;positivity
  apply (mul_le_mul_iff_right₀ (mul_pos k₁ g₁)).mp
  exact ((ok.room.trans m).trans g).trans_eq (by ring)

end
end CoulombR12.PairKernel
