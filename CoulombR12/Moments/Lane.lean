import CoulombR12.Moments.Nearby
import CoulombR12.Moments.Budget

/-! One angular and moment budget for every slot on the same physical prefix. No gap or graph is chosen in setting the threshold. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Moments
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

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

def matched (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  Isolated B e u.ε ∧ P.N^(-p.chi) ≤ angle e

def OpenEdge (B : VlasovBackground) (u : Settings) (p : LocalTestParams) (e : LocalEdge P) :=
  marked B u.ψ e → Separate B u p.nu e

structure Lane (cal : Calibration B) (u : Settings) (r : Coordinates.Range)
    (Λ : Finset ℝ) (d M : ℝ) (l : ℕ) (P : GroupSystem n) : Prop where
  data : Ready cal u r.p Λ d M P
  changes : Changes cal u r.p d P.N
  slots : Slots r Λ d
  index : l ≤ r.g
  tiny : r.p.nu < u.ψ/10^8
  limits : Budget (Scales.params r l) cal u d M P.N
  angular : Angles.Conclusion B P u.ε u.Tbar u.A (Scales.params r l)

theorem smaller (r : Coordinates.Range) (l : ℕ) : (Scales.params r l).nu ≤ r.p.nu :=
  ((Scales.mono r).antitone (Nat.zero_le _)).trans_eq (Scales.start r)

theorem cap (s : Ready cal u r.p Λ d M P) (fine : r.p.nu < u.ψ/10^8)
    (iso : Isolated B e u.ε) (member : Scales.levels r l ∈ Λ) : Angles.cap e (cell B.T B.L0) (Scales.params r l).nu := by
  by_cases tag : marked B u.ψ e
  · exact s.test.marked_cap tag (s.cert _ iso) s.jump member
  exact fun _ => (s.facts e tag iso).cap.trans (Real.rpow_le_rpow_of_exponent_le s.jump.one
    (by linarith [u.pp,smaller r l]))

theorem lane (cal : Calibration B) (u : Settings) (tol : u.ε = cal.tol)
    (sl : Slots r Λ d) (fine : r.p.nu < u.ψ/10^8) (hm : 1 ≤ M)
    (l : ℕ) (hl : l ≤ r.g) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : GroupSystem n}, Ready cal u r.p Λ d M P →
      NoStrictPhysicalLocalTests P (Scales.params r l) B.T u.Tbar u.A → Lane cal u r Λ d M l P := by
  obtain ⟨N₀,ang⟩ := cal.angular u.tp u.ap (Scales.params r l)
  have q : d < (Scales.params r l).nu/100000 :=
    sl.sizes.2.1.trans_le (div_le_div_of_nonneg_right
      (sl.sizes.le (hl.trans (Nat.le_succ _)) le_rfl) (by norm_num))
  have c := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [c.eventually (eventually_ge_atTop N₀),
    c.eventually (budget cal u hm sl.sizes.1 (Scales.params r l) q ((smaller r l).trans fine.le)),
    changes cal u r.p (by linarith [u.pp]) sl.less.le] with n y a z P s test
  rw [←s.size] at y a z
  refine ⟨s,z,sl,hl,fine,a,?_⟩
  rw [tol]
  exact ang y s.setup.h0 s.floor (fun e h => s.cert e (tol.symm ▸ h))
    (fun e w => tol ▸ s.actual.large e w)
    (fun _ h => cap s fine (tol.symm ▸ h) (sl.all l hl)) test

theorem all_lanes (cal : Calibration B) (u : Settings) (tol : u.ε = cal.tol)
    (sl : Slots r Λ d) (fine : r.p.nu < u.ψ/10^8) (hm : 1 ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ l ≤ r.g, ∀ {P : GroupSystem n}, Ready cal u r.p Λ d M P →
      NoStrictPhysicalLocalTests P (Scales.params r l) B.T u.Tbar u.A → Lane cal u r Λ d M l P := by
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using
    ((eventually_all_finset (Finset.range (r.g+1))).mpr fun l h =>
      lane cal u tol sl fine hm l (Nat.le_of_lt_succ (Finset.mem_range.mp h)))

end
end CoulombR12.Moments
