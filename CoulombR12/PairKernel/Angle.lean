import CoulombR12.PairKernel.Reward

/-! Convert the measured small angle into a simultaneous weight and initial velocity bound. -/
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

def Acute (e : LocalEdge P) := angle e ≤ P.N^(-(2*ι₀))

def Fast (B : VlasovBackground) (w : Coordinates.Range) (e g : LocalEdge P) :=
  g.initialScale ≤ 4*raw B w*e.initialScale

def FirstRange (B : VlasovBackground) (A : Graph.Settings) (g : LocalEdge P) :=
  mass B A g ≤ 2*P.N^(1/2-ι₀)

include ok h
lemma heavy_phase (app : U.Applies e) (m : Acute e) : equivalent P e.left e.right := by
  obtain ⟨G,r,_⟩ := app
  have np := P.hN
  have pp : 0 < impact e := G.p_pos
  have qp := h.pq e
  refine Residence.equivalent_of_far (h.sep e 0 h.start) qp ?_
  unfold Acute angle pulseTheta at m
  rw [one_div,Real.rpow_neg np.le] at m
  exact (ok.high.trans ((inv_le_inv₀ (by positivity) (by positivity)).mp m)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (G.minimum 0 h.start) np.le) (sq_nonneg _))

lemma upper (app : U.Applies e) (m : Acute e) :
    mass B A e ≤ P.N^(1-3*ι₀)*e.initialScale^2 := by
  have v := Dates.mass_upper A h.setup.n₃ app
  obtain ⟨G,r,_⟩ := app
  have j : pulseAmp P.N (impact e) e.initialScale = P.N * e.initialScale^2 * angle e ^ 2 := by
    rw [Angles.from_weight G r,Profile.Wscale,r];rfl
  rw [j] at v
  have p : 0 < impact e := G.p_pos
  have nn : 0 ≤ angle e := by unfold angle pulseTheta; positivity [P.hN]
  refine v.trans ((mul_le_mul ok.logH
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn m 2)
      (by positivity [P.hN] : 0 ≤ P.N*e.initialScale^2))
    (by positivity [P.hN]) (by positivity [P.hN])).trans ?_)
  have g : P.N^ι₀*(P.N*(P.N^(-(2*ι₀)))^2) = P.N^(1-3*ι₀) := by
    rw [←Real.rpow_mul_natCast P.hN.le,mul_comm P.N,←Real.rpow_add_one P.hN.ne',
      ←Real.rpow_add P.hN]
    congr 1;push_cast;ring
  rw [mul_right_comm P.N,←mul_assoc,g]

lemma cross (app : U.Applies f) (m : Acute f) (le : Fast B w e f) :
    mass B A f ≤ P.N^(1-ι₀/2)*e.initialScale^2 := by
  refine (upper ok h app m).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.pq f).le le 2) (Real.rpow_pos_of_pos P.hN _).le).trans ?_)
  rw [mul_pow,←mul_assoc,mul_comm (P.N^_)]
  exact mul_le_mul_of_nonneg_right ok.cut (sq_nonneg _)

omit ok in
lemma triangle (ij : i ≠ j) (jl : j ≠ l) (c : equivalent P i l) :
    P.qScale i l 0 ≤ 4*raw B w*P.qScale i j 0 ∨
      P.qScale i l 0 ≤ 4*raw B w*P.qScale j l 0 := by
  have a := h.raw_le i j ij 0 h.start
  have b := h.raw_le j l jl 0 h.start
  have d := norm_sub_le_norm_sub_add_norm_sub (P.x i 0) (P.x j 0) (P.x l 0)
  have f := norm_sub_le_norm_sub_add_norm_sub (P.v i 0) (P.v j 0) (P.v l 0)
  unfold equivalent GroupSystem.r GroupSystem.vRel at c
  unfold GroupSystem.r GroupSystem.vRel at a b
  by_contra! t
  linarith only [a,b,d,f,c,t.1,t.2]

end
end CoulombR12.PairKernel
