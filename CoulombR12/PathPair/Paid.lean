import CoulombR12.PathPair.Cover

/-! Formula launch:W for two edges with the stated separation, and a version for longer paths that discards only very short lags. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.PathPair
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section2.Background
open CoulombR3.Section3
open Spread (atom atom_m)
open CycleVisit (coast)
open FreeDwell (W)
open LaunchPrice (Bin)
open scoped MeasureTheory
attribute [local irreducible] Returns.Force.go Density.move
variable {a T C R D p q r u v s t b d N L : ℝ} {F : FlowData a T}
    {x y z w : PhasePoint} {n : ℕ} {I J : Set ℝ}
open LaunchPrice (gap fine cut pay)
open PairIntegral (Pair cost raw raw_m keep Borel kept_m Paid early close strip sep span)
open FreeLaunch (Rules Target admitted)
open FreeDwell (constant full)
variable {E : ℝ}

variable (b₀ : Rules F C n) (i j : Bin n C)

lemma total (fi : fine i) (fj : fine j) (en : 0 ≤ E) (x z : PhasePoint) :
    Paid (Icc (-a) T) n (narrow F C E) (major b₀ i j E x z) := by
  have g := b₀.cp_pos
  have u := FreeDwell.constant_pos F g
  have h : Paid (Icc (-a) T) n (constant F C*C) (strip (early i a T) (raw F i j x z)) :=
    ⟨by positivity,PairIntegral.early_borel ..,
      PairIntegral.early_price F i j b₀.one b₀.cp fi x z⟩
  have k : Paid (Icc (-a) T) n (constant F C*C) (strip (early j a T) (raw F j i z x)) :=
    ⟨by positivity,PairIntegral.early_borel ..,
      PairIntegral.early_price F j i b₀.one b₀.cp fj z x⟩
  have v : Paid (Icc (-a) T) n (constant F C*span F C E)
      (strip (close F n C E x z) (raw F i j x z)) :=
    ⟨mul_nonneg u.le (PairIntegral.span_nn F g.le en),
      PairIntegral.strip_m (PairIntegral.close_m ..) (raw_m ..),
      PairIntegral.close_price F i j b₀.one b₀.cp en fi x z⟩
  have m := MiddleLag.both F i j b₀.one g.le fi fj x z
  have s := SeparatedLaunch.paid b₀ i j fi x z
  exact ((((h.add k.rev b₀.np).add v b₀.np).add m b₀.np).add s b₀.np)

theorem paid (en : 0 ≤ E) (x z : PhasePoint) :
    Paid (Icc (-a) T) n (fee F C E) (restricted b₀ i j E x z) := by
  rcases LaunchPrice.alternatives F i j x z b₀.one b₀.cp with e|⟨fi,fj⟩
  · have k : Paid (Icc (-a) T) n (full F C) (raw F i j x z) :=
      ⟨full_nn F b₀.cp,raw_m ..,(PairIntegral.all_dates ..).le.trans e⟩
    exact (k.weaken b₀.np (le_max_left _ (narrow F C E))).smaller
      (restricted_borel ..) measurableSet_Icc (fun _ _ _ _ _ => PairIntegral.lower)
  exact ((total b₀ i j fi fj en x z).weaken b₀.np (le_max_right (full F C) _)).smaller
    (restricted_borel ..) measurableSet_Icc (cover b₀ i j fi fj E x · z)

def on_path (x z : PhasePoint) : Pair :=
  keep (fun y s t => admitted b₀ i j x y z s t) (raw F i j x z)

theorem two (en : 0 ≤ E) (h : sep n E x z) :
    cost (Icc (-a) T) (on_path b₀ i j x z) ≤ ENNReal.ofReal (fee F C E * pay n) := by
  have l : on_path b₀ i j x z = restricted b₀ i j E x z := by
    funext y s t
    simp only [on_path,restricted,keep,eligible,h,or_true,and_true]
  rw [l]
  exact (paid b₀ i j en x z).price

end
end CoulombR12.PathPair
