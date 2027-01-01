import CoulombR12.PinDetails.Small

/-! A uniform little-o bound outside the angular window, with the original first moment as an intermediate estimate. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.PinDetails
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open SimpleGraph CoulombR3.Section1

open Moments
open Passages Marks Graph Angles Individual Dates Extraction Sync
open CoulombR3.Section3 CoulombR3.Section2.Particles
open CoulombR3.Section3.PinMoment (first_int first_mono first_shift first_bound
  cubic_nonneg cubic_int amount_mono amount common both charge Copies sec
  pin projected threshold hν recentBudget log_budget window_meas)
variable {n g k i j m l b₀ : ℕ} {N A T D Z d a t b c α β ψ ε ν L K M x y ξ χ : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {r : Coordinates.Range}
    {u : Settings} {f : Sym2 (Fin n) → LocalEdge P} {e : LocalEdge P}
    {f' : Sym2 (Fin n) → LocalEdge Q} {e' : LocalEdge Q}
    {hn : 3 ≤ n} {hc : P.cls = fun _ => 0} {hc' : Q.cls = fun _ => 0} {I H : Full n}
    {E V : Set ℝ} {cal : Calibration B} {Λ : Finset ℝ} {p : LocalTestParams}
    {j₀ : Sym2 (Fin n)} {J : Pins.Request n} {τ : Pins.Times n}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size
variable (w : Lane cal u r Λ d M l P)
    (w' : Lane cal u r Λ d M l Q)

def farCost (cal : Calibration B) (p : LocalTestParams) (N : ℝ) :=
  16*(cal.c^3)⁻¹*cal.theta*N^(-3*p.nu+p.chi)/(hν p N/16) + B.T*cal.K3*slack p N

theorem vanishing (cal : Calibration B) (p : LocalTestParams) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, farCost cal p N ≤ ε*N^(-p.nu) := by
  have h := p.hnu_pos
  have b : -3*p.nu+p.chi < -p.nu + -p.nu := by unfold LocalTestParams.chi; linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),Repeat.power b
    (show 0 ≤ 512*(cal.c^3)⁻¹*cal.theta/ε by positivity [cal.cp,cal.tp]),
    Repeat.power (show -3*p.nu/2 < -p.nu by linarith)
      (show 0 ≤ 2*B.T*cal.K3/ε by positivity [B.hT,cal.pos3])] with N np a u
  rw [Real.rpow_add np (-p.nu) (-p.nu),div_mul_eq_mul_div,div_le_iff₀ he] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at u
  unfold farCost slack hν
  have m : 16*(cal.c^3)⁻¹*cal.theta*N^(-3*p.nu+p.chi)/(N^(-p.nu)/16) ≤ ε*N^(-p.nu)/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [a]
  linarith only [m,u]

include w in
theorem outer (hx : Allowed B u r l d M e x) (h : matched B u (Scales.params r l) e)
    (me : MeasurableSet E) (sub : E ⊆ Icc 0 P.t₁)
    (far : ∀ t ∈ E, hν (Scales.params r l) P.N/8 < |t-pin x|) :
    let H := hν (Scales.params r l) P.N
    let Z := 16*(cal.c^3)⁻¹*angle e * duration e / (H/16) +
        B.T*cal.K3*secondary e (cell B.T B.L0)
    (∀ t ∈ E, |t-pin x|/2 ≤ |t-centre e| ∧ H/16 < |t-pin x|/2) ∧
    moment e E (pin x) ≤ Z ∧ Z ≤ farCost cal (Scales.params r l) P.N := by
  intro H Z
  obtain ⟨F,q,f,_,_,t,g,th,_⟩ := w.data.cert _ h.1
  obtain ⟨near,a,_⟩ := w.close hx h
  have hp : 0 < H := Real.rpow_pos_of_pos P.hN _
  refine ⟨fun t ht => ?_,?_,?_⟩
  · have y : |pin x-centre e| ≤ H/16 := near
    have z : H/8 < |t-pin x| := far t ht
    constructor <;> linarith [abs_sub_le t (centre e) (pin x),abs_sub_comm (centre e) (pin x)]
  · have z := peak_outer F (D:=H/16) (by positivity) near me sub
      (fun v hv => by have a' : H/8 < |v-pin x| := far v hv; linarith) (valid_pin w.data hx.time)
    have c : F.K₃ = cal.K3 := (constants F t g f).2
    rw [theta_eq F q,f,c,t,width_eq F q,Profile.ss,g,q] at z
    exact z
  · rw [theta_eq F q] at th
    apply add_le_add _ (mul_le_mul_of_nonneg_left (w.remaining hx.outside h.1)
      (mul_nonneg B.hT.le cal.pos3.le))
    have hf : 0 < duration e := (width_eq F q) ▸ F.h_pos
    have cp := cal.cp
    have tp := cal.tp
    change 16*(cal.c^3)⁻¹*angle e * duration e / (H/16) ≤
      16*(cal.c^3)⁻¹*cal.theta * _ / (H/16)
    gcongr

end
end CoulombR12.PinDetails
