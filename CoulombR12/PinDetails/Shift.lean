import CoulombR12.PinDetails.Small
import CoulombR12.QuantileDetails.Products

/-! Shifting from closest approach to a projected pin. Includes the average impulse and secondary peak at a separate mark. -/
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

include w in
theorem shifted (iso : Isolated B e u.ε) (hn : 0 ≤ K) (hx : x ∈ band e K) :
    let q := pin x
    moment e (Icc 0 P.t₁) q ≤
       (cal.c^3)⁻¹*angle e + B.T*cal.K3*secondary e (cell B.T B.L0) +
         |q-centre e| * (e.dStar u.Tbar).real univ ∧
    moment e (Icc 0 P.t₁) q ≤
       ((cal.c^3)⁻¹+K*cal.K3)*angle e + B.T*cal.K3*secondary e (cell B.T B.L0) := by
  intro z
  obtain ⟨F,q,f,_,_,t,g,_⟩ := w.data.cert _ iso
  have c : F.K₃ = cal.K3 := (constants F t g f).2
  have mid : moment e (Icc 0 P.t₁) (centre e) ≤
      (cal.c^3)⁻¹*angle e + B.T*cal.K3*secondary e (cell B.T B.L0) := by
    have r₀ := peak_first F le_rfl (x:=F.tau) (by simp)
    rw [zero_mul,add_zero,theta_eq F q,c,t,f,Profile.ss,g,q] at r₀
    exact r₀
  constructor
  · exact (first_shift e w.data.setup.h0 measurableSet_Icc (Subset.refl _) _ _).trans
      (add_le_add mid (mul_le_mul_of_nonneg_left
        (amount_weak w.data e (Subset.refl _)) (abs_nonneg _)))
  have near := peak_first F hn (band_pin q hx)
  rw [theta_eq F q,c,t,f,Profile.ss,g,q] at near
  exact near

include w in
theorem separate (tag : Separate B u (Scales.params r l).nu e) :
    impact e*e.initialScale ≤ P.N^(-1/2-2*(Scales.params r l).nu) ∧
    secondary e (cell B.T B.L0) ≤ P.N^(-11*(Scales.params r l).nu/2)*primary e ∧
    median B u e ∈ band e M := by
  have iso := w.data.marks e tag.tag
  have hi := tag.height.le
  have a : impact e*e.initialScale ≤ P.N^(-1/2-2*(Scales.params r l).nu) := by
    obtain ⟨F,q,_⟩ := w.data.cert e iso
    have eq : F.Dscale = primary e := by rw [F.peak_eq,q];rfl
    have y := QuantileDetails.product_bound (ψ:= -400*(Scales.params r l).nu) F
      (by rw [eq,show -(-400*(Scales.params r l).nu/100) = 4*(Scales.params r l).nu by ring]; exact hi)
    rw [q,show -1/2+ -400*(Scales.params r l).nu/200 = -1/2-2*(Scales.params r l).nu by ring] at y
    exact y
  refine ⟨a,tag.tail.trans ?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg P.hN.le _))
    rw [←Real.rpow_add P.hN]
    exact le_of_eq (congrArg (fun t : ℝ => P.N^t) (by ring))
  exact w.middle_band (fun _ => tag) (w.tag_centre tag) (median_mem w.data e).2.2

end
end CoulombR12.PinDetails
