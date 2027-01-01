import CoulombR12.ElasticCost.Bounds

/-! Separate the initial strip from positive dates, with the same power budget for each. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.ElasticCost
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open scoped Interval
open CoulombR3.Section3 Section2.Particles Diagonal Orbit
open CoulombR3.Section2.Background
open Passages Passages.Angles Passages.Individual
open Restore (Actual)
variable {a T s t u v b H G Q R D L A C M h r p N : ℝ} {n : ℕ}
    {P : GroupSystem n} {i j : Fin n} {e : LocalEdge P} {F : FlowData a T}
    {B : VlasovBackground} {z : PhasePoint} {W : R3} {K : KeplerSolution}
attribute [local irreducible] Density.move
open SignedFlight (Arc)
variable {q c c₀ C₇ L₀ R₀ δ ν : ℝ} {f : Profile P e.left e.right} {cal : Calibration B}
open JumpArc (slope slope_pos Center)
open SignedFlight (Budget impulseError)
variable {β : ℝ}
open CoreEstimate (Journey drift Input price speedCost heightCost)

open Marks (wide)
open CoreEstimate (Match inner debit)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {τ ξ ρ : ℝ}
attribute [local irreducible] Coordinates.Range.g Coordinates.Range.R Sync.size Scales.levels
open JumpScale (Fees Small amount width scaled ratio)
open JumpTest (height nextPeak center cap)
open OrdinaryCost (nearby)
open PinDensity (scaleP Reading)
open Returns (growth Weights Threshold)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
    {cal₀ : Calibration F.base} {Λ : Finset ℝ} {d μ : ℝ}
open PlainJump (Frame Event ceiling)
open TreeVolume (spanR Ed)
open Volume (laws tagged paired)
open Coordinates.Range (Branch)
open FirstEquality (power power_le power_plus)
variable {H₁ : Full n} {br : Branch H₁} {L₁ : Volume.Shell br} {j₁ : Ed br}
    {J : Set (Sym2 (Fin n))} {Y : Set (PhasePoint × RoughPin)} {θ : ℝ}
open ElasticEnergy (Buffer)
open ElasticVolume (allowed covers)
variable {α ζ : ℝ} (bd : PlainPrice.Bounds F S w cal₀ A₁ M τ n)

variable (bnd : Bounds F S w cal₀ M τ α n)
    (op : ¬tagged J br j₁) (ord : j₁.val ∈ br.order.forest.edgeSet) (out : ¬paired br j₁)
    (qp : 0 < q) (hp : 0 < h)

def ex (α : ℝ) := (1-α/3)/2

def short (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings) (Λ : Finset ℝ)
    (d M τ q h : ℝ) (n : ℕ) : Set (PhasePoint × RoughPin) :=
  {y | ∃ (P : GroupSystem n) (e : LocalEdge P), Frame F S w cal₀ A Λ d M τ q h e y ∧
    1 ≤ primary e ∧ y.2.1 ≤ radius n q / q}

def long (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (w : Coordinates.Range) (cal₀ : Calibration F.base) (A : Graph.Settings) (Λ : Finset ℝ)
    (d M τ q h α : ℝ) (n : ℕ) : Set (PhasePoint × RoughPin) :=
  {y | ∃ (P : GroupSystem n) (e : LocalEdge P), Frame F S w cal₀ A Λ d M τ q h e y ∧
    covers T n (scaleP n q h) q τ (limits F S w cal₀ α n) y}

include bd bnd op ord out qp hp in
lemma early (L : Volume.Shell br) (v d : ℝ) (Λ : Finset ℝ) :
    (volume.prod (laws w cal₀ A₁ v L J j₁)) (short F S w cal₀ A₁ Λ d M τ q h n) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ex α+5*τ)/q) := by
  rcases (short F S w cal₀ A₁ Λ d M τ q h n).eq_empty_or_nonempty with u|⟨y,u⟩
  · rw [u,measure_empty];exact bot_le
  obtain ⟨P,e,fr,_⟩ := u
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  have pp := PinDensity.scale_pos np qp hp
  have qu : q ≤ 1 := fr.speed.1.trans (min_le_left ..)
  have z := ElasticVolume.strip nn qp qu (show 1/4 ≤ ex α by unfold ex;linarith [bnd.lim,bd.tp])
  refine OrdinaryCost.box_price (s:=-(M*radius n q / q)) (t:=radius n q / q)
    bd.nn bd.fl op ord out bd.light qp (zero_le_one.trans (TreeVolume.boundsR F.base w.β).1)
    pp (PlainJump.size_pos ..).le (by linarith [bnd.mp] : 0 ≤ 1+M)
    (div_nonneg (Marks.radius_pos np qp).le qp.le) (by exact le_of_eq (by ring)) bd.tp.le
    bnd.cost z ?_ ?_
  · rintro y ⟨_,_,a,_⟩;exact a.lower
  rintro y ⟨_,_,a,h,u⟩;exact a.box ⟨a.early h,u⟩

include bd bnd op ord out qp hp in
lemma late (L : Volume.Shell br) (v d : ℝ) (Λ : Finset ℝ) :
    (volume.prod (laws w cal₀ A₁ v L J j₁)) (long F S w cal₀ A₁ Λ d M τ q h α n) ≤
      ENNReal.ofReal ((n:ℝ)^(-1+2*ex α+5*τ)/q) := by
  have nn : 1 ≤ (n:ℝ) := by linarith [bd.nn]
  have np := zero_lt_one.trans_le nn
  have pp := PinDensity.scale_pos np qp hp
  have m := OrdinaryCost.joint (v:=v) (L:=L) (Y:=long F S w cal₀ A₁ Λ d M τ q h α n)
    bd.nn bd.fl op ord out bd.light qp pp (by rintro y ⟨_,_,a,_⟩;exact a.lower)
  have est := ElasticVolume.motion (T:=T) (Y:=long F S w cal₀ A₁ Λ d M τ q h α n)
    nn qp pp bd.tp.le (show -α/3 ≤ -1+2*ex α by unfold ex;linarith) bnd.mass
    (by rintro y ⟨_,_,_,a⟩;exact a)
  exact (m.trans (mul_le_mul_right est _)).trans (PinDensity.density_price np qp pp bd.light)

end
end CoulombR12.ElasticCost
