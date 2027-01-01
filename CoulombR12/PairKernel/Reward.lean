import CoulombR12.PairKernel.Scales

/-! Lower bounds from the initial atom, the trace and the calibrated singular mass. -/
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

def Light (B : VlasovBackground) (A : Graph.Settings) (μ : ℝ) (e : LocalEdge P) :=
  mass B A e ≤ P.N^μ

lemma mass_nn (B : VlasovBackground) (A : Graph.Settings) (e : LocalEdge P) :
    0 ≤ mass B A e := measureReal_nonneg

include ok h

lemma beginning (he : Light B A μ e) :
    reserve μ P.N ≤ P.r e.left e.right 0 * e.initialScale := by
  refine Residence.reward P.hN (h.sep e 0 h.start) (h.pq e) ((h.initial e).trans ?_)
  rw [Real.rpow_add P.hN]
  exact mul_le_mul ok.logA he (mass_nn ..) (by positivity [P.hN])

lemma radial (he : Light B A μ e) (p₀ : U.Applies e) :
    reserve μ P.N ≤ impact e * e.initialScale := by
  have t := U.lower_bound A.ap A.tp h.setup.n₃ e p₀
  obtain ⟨G,q',_⟩ := p₀
  rw [Angles.from_weight G q',Profile.Wscale,q',pulseAmp,one_div,inv_mul_eq_div,
    div_mul_eq_mul_div,div_le_iff₀ (mul_pos A.ap (log_pos_of_three_le h.setup.n₃)),
    mul_comm U.lower,←le_div_iff₀ U.lp] at t
  have ip₀ : 0 < impact e := G.p_pos
  refine Residence.reward P.hN ip₀ (h.pq e) (t.trans ?_)
  rw [Real.rpow_add P.hN]
  exact le_trans (by change mass B A e * _ / _ ≤ (A.A/U.lower * Real.log P.N) * mass B A e
                     exact le_of_eq (by ring))
    (mul_le_mul ok.logL he (mass_nn ..) (by positivity [P.hN]))

lemma radius (he : Light B A μ e) (ht : t ∈ Icc 0 P.t₁) :
    reserve μ P.N ≤ P.r e.left e.right t := by
  refine Residence.trace_reward P.hN (h.sep e t ht)
    ((h.trace e.left e.right e.property.2.2 t ht).trans ?_)
  rw [Real.rpow_add P.hN]
  have z := mul_le_mul_of_nonneg_left (mul_le_mul ok.logB he (mass_nn ..)
    (by positivity [P.hN])) P.hN.le
  rw [h.total e] at z
  exact le_trans (by ring_nf; exact le_rfl) z

lemma speed (he : Light B A μ e) : base μ P.N ≤ e.initialScale^2 := by
  have b := h.raw_le e.left e.right e.property.2.2 0 h.start
  have c := (le_add_of_nonneg_right (norm_nonneg _)).trans b
  have d := (ok.enough.trans (beginning ok h he)).trans (mul_le_mul_of_nonneg_right c (h.pq e).le)
  rw [mul_assoc] at d
  rw [sq]
  exact (mul_le_mul_iff_right₀ (zero_lt_one.trans_le (one B w))).mp d

lemma light_phase (he : Light B A μ e) : equivalent P e.left e.right :=
  Residence.equivalent_of_far (h.sep e 0 h.start) (h.pq e)
    (Residence.far P.hN ok.light (beginning ok h he) (h.lower e.left e.right e.property.2.2 _ h.start))

end
end CoulombR12.PairKernel
