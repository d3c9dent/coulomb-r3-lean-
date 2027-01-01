import CoulombR3.Section3.AnchorForce
import CoulombR12.Convergence.Background

/-! Generalization of the indicated arguments of CoulombR3.Section3.AnchorForce to the whole interval.
Only the Vlasov bounds and the free extension are used here. -/
open Set Filter MeasureTheory Function
open scoped Classical Topology NNReal ENNReal ContDiff Interval
namespace CoulombR3.Section3.Anchor
open Section1 Section2 SimpleGraph Section2.Sync FirstEquality Specification VelocityTest Spread
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 80000
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {G D : SimpleGraph V} {m k n : ℕ} {N M ζ x : ℝ} {w : Sym2 V → ℝ}
open Section2.Particles Diagonal Orbit Coordinates PinMoment Coordinates.Range Reduction.Blocks
open Coordinates.Replay Repeat Reduction TreeVolume Restoration TreeVolume.Kick
variable {P : GroupSystem n} {H : Full n} {B : CoulombR12.IntervalBackground}
  {A b₀ bM d Z D₀ ε η θ C : ℝ} {r : Coordinates.Range} {U : Pins.Calibration}
  {i j b l M₀ : ℕ} {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {K : ℝ≥0∞}
  {q : Branch H} {J : H.coe.Subgraph} {a : Route r H} {p₁ : Seat a}
  {tree : G.IsTree} {o : V} {ν : V → Measure RoughPin}
  {L : RoughSpatialField} {data : RoughFieldData B.Tbar B.T}
  {R M' W s t S : ℝ} {z z' : PhasePoint}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine Coordinates.Range.g
variable {u₀ v₀ : a.J.verts} {t₀ : Pins.Times n} {z₂ : Phases (Ed a.q) × PhasePoint}
  {time₀ : TreeVolume.Times a.q} {Y : Full n} {G₀ : ℝ}
variable {u v a₀ ρ ρ₀ t₁ t₂ c₀ : ℝ} {f : R3 → R3}

def clockOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) := min B.T (max 0 t)

lemma clock_memOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) : clockOnInterval B t ∈ Icc 0 B.T :=
  ⟨le_min B.hT.le (le_max_left ..),min_le_left ..⟩

lemma clock_eqOnInterval (h : t ∈ Icc 0 B.T) : clockOnInterval B t = t :=
  by rw [clockOnInterval,max_eq_right h.1,min_eq_right h.2]

lemma clock_contOnInterval (B : CoulombR12.IntervalBackground) : Continuous (clockOnInterval B) :=
  continuous_const.min (continuous_const.max continuous_id)

def dynOnInterval (B : CoulombR12.IntervalBackground) (f : R3 → R3) (t : ℝ) (z : Pair) : Pair :=
  ((z.1.2, B.E (clockOnInterval B t) z.1.1 + f (sep z)), (z.2.2, B.E (clockOnInterval B t) z.2.1 - f (sep z)))

namespace Cut
variable (F : Cut N ρ)

def lipCOnInterval (B : CoulombR12.IntervalBackground) := max 1 (B.L0 + 2*(F.K:ℝ))

lemma nonnegOnInterval (B : CoulombR12.IntervalBackground) : 0 ≤ F.lipCOnInterval B := zero_le_one.trans (le_max_left ..)

lemma contOnInterval (B : CoulombR12.IntervalBackground) : Continuous (fun p : ℝ × Pair => dynOnInterval B F.force p.1 p.2) := by
  have e : Continuous (fun p : ℝ × R3 => B.E (clockOnInterval B p.1) p.2) :=
    B.hE_cont.comp_continuous ((clock_contOnInterval B).comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨clock_memOnInterval B _,trivial⟩)
  have h : Continuous (fun p : ℝ × Pair => F.force (sep p.2)) :=
    F.lip.continuous.comp (continuous_snd.fst.fst.sub continuous_snd.snd.fst)
  exact (continuous_snd.fst.snd.prodMk
    ((e.comp (continuous_fst.prodMk continuous_snd.fst.fst)).add h)).prodMk
    (continuous_snd.snd.snd.prodMk ((e.comp (continuous_fst.prodMk continuous_snd.snd.fst)).sub h))

lemma boundOnInterval (B : CoulombR12.IntervalBackground) (t : ℝ) (x y : Pair) :
    ‖dynOnInterval B F.force t x - dynOnInterval B F.force t y‖ ≤ F.lipCOnInterval B * ‖x-y‖ := by
  have l := (norm_fst_le (x-y))
  have r := (norm_snd_le (x-y))
  have h : ‖sep x - sep y‖ ≤ 2*‖x-y‖ := by
    rw [sep,sep,sub_sub_sub_comm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add ((norm_fst_le _).trans l) ((norm_fst_le _).trans r))
  have m := (F.lip.norm_sub_le (sep x) (sep y)).trans
    (mul_le_mul_of_nonneg_left h F.K.coe_nonneg)
  have v := le_mul_of_one_le_left (norm_nonneg (x-y)) (show 1 ≤ F.lipCOnInterval B from le_max_left ..)
  have p := mul_le_mul_of_nonneg_right (show B.L0+2*(F.K:ℝ) ≤ F.lipCOnInterval B from le_max_right ..)
    (norm_nonneg (x-y))
  have a := (B.hE_lip_global (clockOnInterval B t) x.1.1 y.1.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans l) B.hL0)
  have b := (B.hE_lip_global (clockOnInterval B t) x.2.1 y.2.1).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans r) B.hL0)
  simp only [dynOnInterval,Prod.mk_sub_mk,Prod.norm_def,max_le_iff] at *
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact v.1.2
  · rw [add_sub_add_comm]
    exact (norm_add_le ..).trans (by linarith only [a,p,m])
  · exact v.2.2
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith only [b,p,m])

end Cut
end
end CoulombR3.Section3.Anchor
