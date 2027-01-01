import CoulombR12.VelocityPath.Move

/-! The same comparison radius in all bins, including the last bin where only boundedness is needed. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.VelocityPath
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section3 CoulombR3.Section2.Particles Diagonal Orbit Coordinates
open Sync Passages Monitor
open CoulombR3.Section4.Marginal (Free)
open Returns Exceptional CoulombR3.Section2.Background
open CoulombR12.Comparison (monitor)
open Passages.Angles (Calibration)
variable {n k b m : ℕ} {a T C D Z d M v L α β ε s r t y χ δ ρ : ℝ}
    {F : FlowData a T} {B : GroupSystem n} {w : Coordinates.Range}
    {A : Graph.Settings} {cal : Calibration F.base} {Λ : Finset ℝ}
    {W : Weights} {S : Threshold W (Initial.law F.extended)}
    {w₀ : Targets} {x : Free n} {i j : Fin n} {hn : 3 ≤ n} {hc : B.cls = fun _ => 0}
    {c₀ d₁ D₁ : ℝ} {m₁ : ℕ} {X : Set (State n)}
    {obs : Observation F w A D Z Λ (monitor F S c₀ d₁ D₁ m₁ n) β X}
attribute [local irreducible] Density.move Coordinates.Range.g Coordinates.Range.R Sync.size
    Pins.Powers.wide Pins.Powers.levels Pins.Powers.fine
open SimpleGraph Binned
open VelocityTest (radExp Row)
open Restoration (R Rp single one_cont edgeX)
open Restore (Actual unpaid)
variable {e f : LocalEdge B} {Q h η : ℝ} {J : Full n}
    (tr : Stopped F w A D Z Λ w₀ hn hc x)

open TreeVolume (spanR boundsR)
open Exceptional (domainSize)
open Exceptional.Application (move_bound)

def radiusAt (n : ℕ) (M ρ θ : ℝ) := (n:ℝ)^(radExp M ρ+θ)

structure Wide (F : FlowData a T) (w : Coordinates.Range) (θ : ℝ) (n : ℕ) : Prop where
  one : 1 ≤ (n:ℝ)
  pos : 0 < θ
  phase : spanR F.base w.β + domainSize F.toDensity (spanR F.base w.β) ≤
    errorFee F w * (n:ℝ)^θ
  initial : 2*spanR F.base w.β ≤ radius F w * (n:ℝ)^θ

variable {θ : ℝ}
theorem wide (F : FlowData a T) (w : Coordinates.Range) (hp : 0 < θ) :
    ∀ᶠ n in atTop, Wide F w θ n := by
  have g := fee_pos F w
  have q := radius_pos F w
  filter_upwards [eventually_ge_atTop 1,Subpower.const
    ((spanR F.base w.β + domainSize F.toDensity (spanR F.base w.β))/errorFee F w) θ hp,
    Subpower.const (2*spanR F.base w.β/radius F w) θ hp] with n p a b
  exact ⟨by exact_mod_cast p,hp,(div_le_iff₀' g).mp a,(div_le_iff₀' q).mp b⟩

variable (sw : Wide F w θ n) (bd : Binned.Bound F w A B)
    (ct : Controlled F w A ρ B) (rp : 0 < ρ)
    (act : Actual F.base B)
    (ok : 1 ≤ M ∨ Binned.Light F A B J M) (mn : 3/10 ≤ M)

include sw in
lemma plain : (n:ℝ)^radExp M ρ ≤ radiusAt n M ρ θ :=
  Real.rpow_le_rpow_of_exponent_le sw.one (by linarith [sw.pos] : radExp M ρ ≤ radExp M ρ+θ)

include sw rp in
lemma floor (l : 1 ≤ M) : (n:ℝ)^θ ≤ radiusAt n M ρ θ :=
  Real.rpow_le_rpow_of_exponent_le sw.one (by unfold radExp;linarith : θ ≤ radExp M ρ+θ)

include sw mn rp in
lemma fits (d : v ≤ 1/100) : boxScaleP0 n v ≤ radiusAt n M ρ θ := by
  rw [boxScaleP0,←Real.rpow_add (zero_lt_one.trans_le sw.one)]
  unfold radiusAt radExp
  apply Real.rpow_le_rpow_of_exponent_le sw.one
  linarith [sw.pos]

include bd in
lemma bounded (hn : 3 ≤ n) (i : Fin n) (ht : t ∈ Icc 0 B.t₁) :
    ‖history B t i‖ ≤ spanR F.base w.β := by
  let u : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  by_cases a : i = u
  · exact (bd i j (by rw [a];exact fun h => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h)) t ht).root
  exact (bd i u a t ht).root

include sw bd ct rp act ok mn in
theorem admits (hn : 3 ≤ n) (i : Fin n) (m : i ∈ J.verts) :
    Smooth F w B i (radiusAt n M ρ θ) := by
  intro t ht
  rcases ok with a|a
  · rw [dist_eq_norm]
    have g := move_bound F.toDensity F.origin (show t ∈ Icc 0 T from ⟨ht.1,ht.2.trans act.stop⟩)
      (bounded bd hn i (show (0:ℝ) ∈ Icc 0 B.t₁ from ⟨le_rfl,act.ph.nn⟩))
    exact (norm_sub_le ..).trans ((add_le_add (bounded bd hn i ht) g).trans
      (sw.phase.trans (mul_le_mul_of_nonneg_left (floor sw rp a) (fee_pos F w).le)))
  exact (smooth act ct (by linarith : 0 ≤ M) (a i m) t ht).trans
    (mul_le_mul_of_nonneg_left (plain sw) (fee_pos F w).le)

include sw bd ct rp act mn in
theorem close (hn : 3 ≤ n) (m : e.left ∈ J.verts) (l : e.right ∈ J.verts)
    (t : 1 ≤ M ∨ (Binned.Light F A B J M ∧
      ∃ Q, Near w F e Q ∧ Q ≤ (n:ℝ)^radExp M ρ)) :
    dist (history B 0 e.left) (history B 0 e.right) ≤ radius F w*radiusAt n M ρ θ := by
  rcases t with a|⟨u,Q,y,c⟩
  · have z : (0:ℝ) ∈ Icc 0 B.t₁ := ⟨le_rfl,act.ph.nn⟩
    rw [dist_eq_norm]
    refine (norm_sub_le ..).trans ((add_le_add (bounded bd hn _ z) (bounded bd hn _ z)).trans ?_)
    rw [←two_mul]
    exact sw.initial.trans (mul_le_mul_of_nonneg_left (floor sw rp a) (radius_pos F w).le)
  exact (approach act (smooth act ct (by linarith : 0 ≤ M) (u _ m))
    (smooth act ct (by linarith : 0 ≤ M) (u _ l)) y c).trans
    (mul_le_mul_of_nonneg_left (plain sw) (radius_pos F w).le)

end
end CoulombR12.VelocityPath
