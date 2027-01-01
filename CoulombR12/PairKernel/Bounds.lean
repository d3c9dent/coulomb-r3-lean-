import CoulombR12.PairKernel.Dyadic

/-! One comparison constant for every enlarged radius, path, dyadic scale and subprefix. -/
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

/-- The trajectory has a true witness throughout the closed prefix. -/
structure Admit (a : ℝ) (P : GroupSystem n) (K μ : ℝ)
    (i : Fin n) (X : ℝ → PhasePoint) : Prop where
  cont : ContinuousOn X (Icc (-a) P.t₁)
  near : Close a P i X (K*thick μ P.N)

def Tight (a : ℝ) (P : GroupSystem n) (μ : ℝ)
    (X Y : ℝ → PhasePoint) (D : ℝ) :=
  ∀ s ≤ P.t₁, ∀ δ, thick μ P.N ≤ δ →
    TwoChords.peak (Icc (-a) s) (thin μ P.N) δ X Y ≤ ENNReal.ofReal (D/thin μ P.N)

def Speed (a : ℝ) (P : GroupSystem n) (X Y : ℝ → PhasePoint) (C : ℝ) :=
  ∀ t ∈ Icc (-a) P.t₁, ‖(X t).2-(Y t).2‖ ≤ C

def Strong (a : ℝ) (P : GroupSystem n) (μ : ℝ)
    (X Y : ℝ → PhasePoint) (C q : ℝ) :=
  Speed a P X Y (C*q) ∧ Tight a P μ X Y (C/q)

structure Rates (w : Coordinates.Range) (U : Calibration B) (K E C : ℝ) : Prop where
  first : 1 ≤ E
  one : 1 ≤ C
  crude : price (shellC B w.β) E ≤ C
  basic : raw B w + 2*E ≤ C
  direct : price (shellC B w.β) E*(gain U K*U.Cq) ≤ C
  smooth : raw B w*(U.Cq*gain U K) + 2*(E*gain U K) ≤ C
  quick : 8*raw B w*gain U K ≤ C

theorem rates (w : Coordinates.Range) (U : Calibration B) (K : ℝ) (k : 1 ≤ E) :
    ∃ C, Rates w U K E C := by
  let p := price (shellC B w.β) E
  let g := gain U K
  let r := raw B w
  let d := max 1 (max p (max (r+2*E) (max (p*(g*U.Cq))
    (max (r*(U.Cq*g)+2*(E*g)) (8*r*g)))))
  refine ⟨d,k,?_ ,?_ ,?_ ,?_ ,?_ ,?_⟩ <;> simp [d,p,r,g,le_max_iff]

lemma thin_pos (pn : 0 < N) (μ : ℝ) : 0 < thin μ N := Real.rpow_pos_of_pos pn _
lemma thick_pos (pn : 0 < N) (μ : ℝ) : 0 < thick μ N := Real.rpow_pos_of_pos pn _

variable (bf : Facts F.base w A cal P)
    (x₁ : Admit a P E μ i X) (x₂ : Admit a P E μ j Y)
    (c : Rates w cal K E C)
include bf x₁ x₂

lemma near_bound (d : i ≠ j) (ht : t ∈ Icc (-a) P.t₁) :
    ‖(X t).2-(Y t).2‖ ≤ raw F.base w*P.qScale i j (max t 0) + 2*(E*thick μ P.N) := by
  have ht' : max t 0 ∈ Icc 0 P.t₁ := ⟨le_max_right ..,max_le ht.2 bf.start.2⟩
  have v := (Residence.near.pair (B:=Monitor.clock F) (P:=P) (i:=i) (j:=j)
    (X:=X) (Y:=Y) (E:=E*thick μ P.N) x₁.near x₂.near ht).2
  refine v.trans (add_le_add ?_ le_rfl)
  exact (le_add_of_nonneg_left (norm_nonneg (P.x i (max t 0) - P.x j (max t 0)))).trans
    (bf.raw_le _ _ d _ ht')

include c in
lemma kernel_bound (d : i ≠ j) (eq : equivalent P i j)
    (pq : 0 < q) (minq : ∀ t ∈ Icc 0 P.t₁, q ≤ P.qScale i j t)
    (pc : price (shellC F.base w.β) E ≤ D*q) : Tight a P μ X Y D := by
  intro s hs δ ed
  have u := Icc_subset_Icc (le_refl (-a)) hs
  have bp := thin_pos P.hN μ
  refine (occupation F bf.shell (Residence.shellC_pos ..) d c.first pq minq eq bf.start.2
    x₁.near x₂.near hs (x₁.cont.mono u) (x₂.cont.mono u) bp
    ((thick_pos P.hN _).trans_le ed) ed).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (mul_pos bp pq) bp]
  exact (mul_le_mul_of_nonneg_right pc bp.le).trans_eq (by ring)

end
end CoulombR12.PairKernel
