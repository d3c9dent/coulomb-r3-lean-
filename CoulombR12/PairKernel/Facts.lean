import CoulombR12.PairKernel.Occupation

/-! Shell, velocity, initial charge and calibration on the actual stopped history. -/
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

def raw (B : VlasovBackground) (w : Coordinates.Range) :=
  (localPair_profile_bounds.{0} B w.β).choose

lemma one (B : VlasovBackground) (w : Coordinates.Range) : 1 ≤ raw B w :=
  (localPair_profile_bounds.{0} B w.β).choose_spec.choose_spec.1

def mass (B : VlasovBackground) (A : Graph.Settings) (e : LocalEdge P) :=
  Marks.weight e B.T A.Tbar A.A

structure Facts (B : VlasovBackground) (w : Coordinates.Range) (A : Graph.Settings)
    (cal : Calibration B) (P : GroupSystem n) : Prop where
  setup : Monitor.Setup P
  stop : P.t₁ ≤ B.T
  shell : Shell P (shellC B w.β)
  trace : Residence.Trace B w.β A.A P
  lower : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁, P.N^(-(1/3:ℝ)) ≤ P.qScale i j t
  raw_le : ∀ i j, i ≠ j → ∀ t ∈ Icc 0 P.t₁,
    P.r i j t + ‖P.vRel i j t‖ ≤ raw B w * P.qScale i j t
  fits : ∀ e : LocalEdge P, Individual.Isolated B e cal.tol → cal.Applies e

lemma basic (tr : Monitor.Stopped F w A D Z Λ w₀ hn hc x)
    (facts : Comparison.Facts cal w A P) (supply : cal.Supply.{0} w.β) :
    Facts F.base w A cal P := by
  have sys : IsPhysicalSystem F.base (trial F.extended n) x.val P.t₁ P := tr.orbit
  obtain ⟨oc,tc⟩ := Residence.measured sys hn A.ap facts.groups
  have u := (localPair_profile_bounds.{0} F.base w.β).choose_spec.choose_spec.2.2.2 sys facts.groups
  refine ⟨tr.setup,sys.2.1,oc,tc,
    fun _ _ h _ t => (localPair_trace_of_bulk sys hn A.ap facts.groups h t).1,?_,
    supply sys facts.groups⟩
  intro i j ij t ht
  have hh := (u i j ij).1 t ht
  change _ ≤ raw F.base w at hh
  have c := one F.base w
  unfold GroupSystem.qScale
  have r := inv_nonneg.mpr (Real.sqrt_nonneg (P.N*P.r i j t))
  rcases min_choice (1:ℝ) (P.r i j t + ‖P.vRel i j t‖ + (Real.sqrt (P.N*P.r i j t))⁻¹) with z|z
  · rw [z,mul_one]; linarith only [hh,r]
  rw [z]
  exact (le_add_of_nonneg_right r).trans
    (le_mul_of_one_le_left (by unfold GroupSystem.r; positivity) c)

namespace Facts
variable {cal' : Calibration B} (h : Facts B w A cal' P)
include h

lemma start : (0:ℝ) ∈ Icc 0 P.t₁ :=
  ⟨le_rfl,h.setup.h0 ▸ P.ht⟩

lemma sep (e : LocalEdge P) (t : ℝ) (ht : t ∈ Icc 0 P.t₁) :
    0 < P.r e.left e.right t := (Marks.trace h.setup.h0 e).pos t ht

lemma pq (e : LocalEdge P) : 0 < e.initialScale := h.setup.toSetup.pos e

lemma total (e : LocalEdge P) : mass B A e = P.totalWeight e.left e.right B.T A.A :=
  P.pulseWeightMeasure_real_univ _ _ h.setup.h0 e.property.2 (h.sep e) B.hT A.tp A.ap h.setup.n₃ h.stop

lemma initial (e : LocalEdge P) :
    (P.N * P.r e.left e.right 0 ^ 2 * e.initialScale^2)⁻¹ ≤
      A.A*Real.log P.N*mass B A e := by
  rw [h.total,P.pulseWeight_total_formula e.left e.right h.setup.h0 e.property.2 (h.sep e)
    B.hT h.setup.n₃ h.stop,←mul_assoc,mul_inv_cancel₀ (mul_pos A.ap
      (log_pos_of_three_le h.setup.n₃)).ne',one_mul]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right
    (mul_nonneg (inv_nonneg.mpr (blockLen_pos B.hT h.setup.n₃).le) (P.I_int_nonneg _ _ _)))
    (P.W_int_nonneg (h.sep e) measurableSet_Icc le_rfl)
end Facts

end
end CoulombR12.PairKernel
