import CoulombR12.IntervalDetails.Large

/-! Integrate the true cubic kernel over the full physical charge window. The normalized tail retains the square of h/H and the actual secondary height. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.IntervalDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1 CoulombR3.Section3 Section2.Particles Diagonal Orbit Coordinates Sync
open Passages Passages.Angles
open Passages.Individual (Isolated)
open IntervalEvent (Hit)
open IntervalTail (span Costs)
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
variable {n : ℕ} {a T C Z d M v L α β ε s r t y χ δ ρ N Q q x H ψ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {e f : LocalEdge B} {p : LocalTestParams} {s₁ s₂ : ℝ}
    {J : Pins.Request n} (reg : Dates.Ready cal A w.p Λ d M B)
    (hit : Hit F A p s₁ s₂ e) (cost : Costs cal A p B.N)

variable (big : B.N^(-A.ψ/200) < (f.dStar A.Tbar).real univ)
  (adj : e.Adj f) (iso : Isolated F.base f A.ε)
  (off : ¬Marks.marked F.base A.ψ f) (read : Dates.Reading F.base A w f J d M t)

lemma tail (G : Profile B f.left f.right) (q : G.Q = f.initialScale)
    (h : 0 < H) (away : ∀ x ∈ window e p, H ≤ |x-centre f|) :
    charge e f p ≤
      (G.c^3)⁻¹ * G.Dscale * (duration f/H)^2 + G.K₃*G.ss := by
  have hp := G.h_pos
  have np := B.hN
  let U := Icc (0:ℝ) B.t₁ ∩ {x | H/G.h * G.h ≤ |x - G.tau|}
  have sub : window e p ∩ Ioc 0 B.t₁ ⊆ U := by
    intro x hx
    refine ⟨Ioc_subset_Icc_self hx.2,?_⟩
    change H/G.h * G.h ≤ |x - G.tau|
    rw [div_mul_cancel₀ _ hp.ne']
    exact away _ hx.1
  have i : IntegrableOn (fun x => (B.N * B.r f.left f.right x ^ 3)⁻¹) U :=
    G.cubic_integrable.mono_set inter_subset_left
  have z : charge e f p =
      ∫ x in window e p ∩ Ioc 0 B.t₁, (B.N * B.r f.left f.right x ^ 3)⁻¹ := by
    simp only [charge,GroupSystem.D_int,mul_inv,integral_const_mul]
  rw [z,←width_eq G q]
  refine (setIntegral_mono_set i (Eventually.of_forall fun _ => by unfold GroupSystem.r; positivity)
    sub.eventuallySubset).trans ((G.cubic_tail (M:=H/G.h) (by positivity)).trans ?_)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_
    (by positivity [G.hc,G.Dscale_pos] : 0 ≤ (G.c^3)⁻¹*G.Dscale)) le_rfl
  rw [←inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (inv_anti₀ (by positivity : 0 < H / G.h) (le_add_of_nonneg_left zero_le_one)).trans_eq
    (inv_div ..)

include reg iso in
lemma normalized : primary f ≤ A.A * Real.log B.N / cal.lower * Dates.mass F.base A f := by
  have ap := reg.cert f iso
  have pay := cal.lower_bound A.ap A.tp reg.setup.n₃ f ap
  obtain ⟨G,q,_⟩ := ap
  have cp := cal.lp
  have lp := Real.log_pos (show 1 < B.N by linarith [reg.setup.n₃])
  have ap₀ := A.ap
  rw [from_weight G q] at pay
  rw [show primary f = G.Dscale by rw [G.peak_eq,q];rfl,G.Dscale_eq]
  refine (mul_le_of_le_one_left G.Wscale_pos.le G.hQ1).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pay
    (show 0 ≤ A.A * Real.log B.N / cal.lower by positivity))
  exact le_of_eq (by field_simp)

end
end CoulombR12.IntervalDetails
