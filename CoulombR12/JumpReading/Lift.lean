import CoulombR12.CoreEstimate.Journey

/-! The two initial preimages of the signed correction, launched at a common position. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section1 CoulombR3.Section2
namespace CoulombR12.JumpReading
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
open MarkPins (child Forecast enlarged)
open Returns
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)} {J J₁ : Set PhasePoint}
    {R₁ R₂ R₃ ρ τ ψ ξ σ : ℝ} {x y : PhasePoint} {cal₀ : Calibration F.base}
    {d : Input cal₀ f β C₇ s H G} {m : Journey F cal₀ f C₇ β G s b t K}

def lift (F : FlowData a T) (s : ℝ) (z : PhasePoint) : PhasePoint :=
  F.toDensity.move s 0 z

def Seen (F : FlowData a T) (J : Set PhasePoint) (p s : ℝ) (z : PhasePoint) (w : R3) :=
  MarkPins.signal F J p (child F s z (0,w)) z

lemma Seen.parent (h : Seen F J p s z W) : z ∈ enlarged J p := by
  obtain ⟨_,x,⟨_,j,_⟩,_,u⟩ := h
  exact ⟨x,j,u⟩

lemma back (hs : s ∈ Icc 0 T) :
    child F s (lift F s (SignedFlight.first P e s W)) (0,-W) =
      lift F s (SignedFlight.second P e s W) := by
  rw [child,lift,lift,F.toDensity.inverse_move hs F.origin,SignedFlight.split_vel]

lemma entry (hs : s ∈ Icc 0 T) (ini : history P 0 i ∈ Initial.inner F S n)
    (first : ‖history P s i - F.toDensity.move 0 s (history P 0 i)‖ ≤ R₁)
    (second : ‖history P s i - z‖ ≤ R₂)
    (fit : growth F.toDensity*(R₁+R₂) ≤ (n:ℝ)^(-(1/5:ℝ))) :
    lift F s z ∈ PinDensity.nearby F S n := by
  have e : dist z (F.toDensity.move 0 s (history P 0 i)) ≤ R₁+R₂ := by
    rw [dist_eq_norm,add_comm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (by rw [norm_sub_rev];exact second) first)
  refine ⟨_,ini,?_⟩
  have j := (F.toDensity.move_lipschitz hs F.origin).dist_le_mul z
    (F.toDensity.move 0 s (history P 0 i))
  rw [F.toDensity.inverse_move F.origin hs] at j
  exact j.trans ((mul_le_mul_of_nonneg_left e (Returns.growth_pos _).le).trans fit)

lemma gap (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    Chart.gap F.toDensity 0 0 (lift F s y,lift F s x) t =
      dist (F.toDensity.move s t y).1 (F.toDensity.move s t x).1 := by
  simp only [Chart.gap,Force.zero_go,lift,F.toDensity.move_comp hs F.origin ht]

lemma dist_le (e : LocalEdge P)
    (left : ‖history P t e.left-x‖ ≤ R) (right : ‖history P t e.right-y‖ ≤ R) :
    dist y.1 x.1 ≤ R+P.r e.left e.right t+R := by
  have k : dist y.1 (P.x e.right t) ≤ R := by
    rw [dist_comm,dist_eq_norm]
    exact (le_max_left ..).trans right
  have l : dist (P.x e.left t) x.1 ≤ R := by
    rw [dist_eq_norm];exact (le_max_left ..).trans left
  have h : dist (P.x e.right t) (P.x e.left t) = P.r e.left e.right t := by
    rw [dist_comm,dist_eq_norm];rfl
  exact (dist_triangle _ (P.x e.left t) _).trans
    (add_le_add ((dist_triangle _ (P.x e.right t) _).trans (add_le_add k h.le)) l)

end
end CoulombR12.JumpReading
