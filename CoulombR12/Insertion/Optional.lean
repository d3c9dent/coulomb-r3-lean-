import CoulombR12.Insertion.Inputs

/-! The optional insertion is controlled by its physical inverse-cube mass. The outer-quantile type is fixed across copies and has no graph-weight restriction. -/
open Set MeasureTheory Filter Function SimpleGraph Metric
open scoped BigOperators Classical ENNReal NNReal Topology Interval RealInnerProductSpace Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.Insertion
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Sync
open Reduction.Blocks Diagonal Orbit Coordinates Coordinates.Replay
open PinMoment (edge common pin regularAt synchronized)
open Passages
open Passages.Angles (Calibration primary)
variable {n k i j r z : ℕ} {N X Y d₀ δ M K ε η α β σ g h b a v : ℝ}
    {P Q : GroupSystem n} {B : VlasovBackground} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration B} {Λ : Finset ℝ}
    {T : Twin P Q} {H : Full n} {S : Set (Sym2 (Fin n))} {t : Pins.Times n}
    {D : Path (duration P Q) (Op (State n))} {L : Layout H.verts}
    {F R : SimpleGraph H.verts} {d : H.verts → ℕ} {e : Sym2 H.verts}
    {E J Z : Finset (Sym2 H.verts)} {l : List (Replay.Move H.verts)}
    {π : Plan H.verts} {W : CoordPowers z}
attribute [local irreducible] Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
  Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels

variable (u : Inputs T w cal A Λ k r M K d₀ H S t)

def power (w : Coordinates.Range) (A : Graph.Settings) := min w.p.a (A.ψ/100)

def chosen (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range)
    (e : LocalEdge P) : Bool → Prop
  | false => (e.dStar A.Tbar).real univ ≤ P.N^(-w.p.a/2)
  | true => Individual.Isolated B e A.ε ∧ primary e ≤ P.N^(-A.ψ/100)

def Chosen (B : VlasovBackground) (A : Graph.Settings) (w : Coordinates.Range) (H : Full n)
    (π : Plan H.verts) (hn : 3 ≤ n) (hc : P.cls = fun _ => 0) (o : Bool) :=
  ∀ e, π.middle = some e → chosen B A w (edge H hn hc e) o

lemma exists_type (cal : Calibration B) {e : LocalEdge P}
    (h : Outer.delete cal A w.p e) : ∃ o, chosen B A w e o := by
  rcases h with h|h
  · exact ⟨true,h.1,h.2.1.le⟩
  exact ⟨false,h.2⟩

structure Extra (w : Coordinates.Range) (cal : Calibration B) (A : Graph.Settings) (r : ℕ)
    (δ N : ℝ) : Prop where
  absorb : 4*cal.K3*N^(-A.ψ/100) ≤ 4*N^(-power w A/2)
  room : ∀ X, 0 ≤ X → X ≤ N^((Scales.params w r).chi/1000) →
    Room X (2*X) 0 (extra (power w A) N) δ

theorem optional (cal : Calibration B) (fine : w.p.nu < A.ψ/10^8) (r : ℕ) (dp : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Extra w cal A r δ n := by
  have lt : -A.ψ/100 < -power w A/2 := by
    unfold power
    linarith [A.pp,min_le_right w.p.a (A.ψ/100)]
  have chi : (Scales.params w r).chi/1000 < power w A/2 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2),power,lt_min_iff]
    have step : (Scales.params w r).nu ≤ w.p.nu := Scales.at_most w r
    unfold LocalTestParams.chi
    have t := w.p.twelve_chi_le_five_a
    unfold LocalTestParams.chi at t
    constructor <;> linarith only [t,step,fine,w.p.hnu_pos,A.pp]
  apply tendsto_natCast_atTop_atTop.eventually
  filter_upwards [eventually_gt_atTop (0:ℝ),power' lt (abs_nonneg cal.K3),extra_room chi dp]
    with N np b h
  have g := mul_le_mul_of_nonneg_right (le_abs_self cal.K3) (Real.rpow_nonneg np.le (-A.ψ/100))
  exact ⟨by linarith only [b,g],h⟩

include u in
theorem prescribed {o : Bool} (ex : Extra w cal A r δ n)
    (mem : e ∈ edges H.coe) (h : chosen B A w (edge H T.size T.l.one e) o)
    (h' : chosen B A w (edge H T.size T.r.one e) o)
    (old : Ordered T H.verts L J Y X) (fit : L.Fits (duration P Q))
    (dis : e ∉ J) (yp : 0 ≤ Y) (yu : Y ≤ (n:ℝ)^((Scales.params w r).chi/1000)) :
    Ordered T H.verts L ({e} ∪ J) (2*Y) (δ+X) := by
  apply one old fit (Finset.disjoint_singleton_left.mpr dis) (ex.room Y yp yu)
  intro _ _ _ _ y
  apply Twin.weak y (embedded mem) (R:=4*(n:ℝ)^(-power w A/2))
  have a := Moments.removed (a:=0) u.first u.second u.compare le_rfl
    (edge H T.size T.l.one e) (edge H T.size T.r.one e)
  cases o with
  | false =>
    have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from le_trans (by decide) T.size)
    exact (a.2.2.1 h h').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le np
        (by unfold power; linarith [min_le_left w.p.a (A.ψ/100)] : -w.p.a/2 ≤ -power w A/2))
        (by norm_num))
  | true =>
    change _ ∧ _ at h h'
    exact (a.2.2.2 h.1 h'.1 h.2 h'.2).trans ex.absorb

end
end CoulombR12.Insertion
