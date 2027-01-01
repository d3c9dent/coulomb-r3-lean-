import CoulombR12.JumpReading.Lift

/-! Distant physical hits and independent incoming marks both give the required signal. -/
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

lemma origin (h : history P 0 i ∈ Initial.inner F S n) :
    history P 0 i ∈ PinDensity.nearby F S n :=
  ⟨_,h,by rw [dist_self];positivity⟩

theorem actual (m : Journey F cal₀ f C₇ β G s b t K) (hs : s ∈ Icc 0 T)
    (ht : t ∈ Icc 0 T) (dt : Initial.lag F ≤ |t-s|)
    (left : lift F s (SignedFlight.first P e s (K.v b)) ∈ J)
    (right : lift F s (SignedFlight.second P e s (K.v b)) ∈ J)
    (pp : 0 ≤ p)
    (allow : drift cal₀ C₇*G+P.r e.left e.right t+drift cal₀ C₇*G ≤ p) :
    Seen F J p s (lift F s (SignedFlight.first P e s (K.v b))) (-K.v b) := by
  unfold Seen
  rw [back hs]
  refine ⟨_,_,⟨right,left,s,hs,t,ht,dt,?_,?_⟩,by rw [dist_self];exact pp,
    by rw [dist_self];exact pp⟩
  · rw [gap hs hs,F.toDensity.move_self hs,F.toDensity.move_self hs]
    exact (dist_self _).trans_le pp
  rw [gap hs ht]
  exact (dist_le e m.left m.right).trans allow

lemma forecast (left : history P 0 e.left ∈ J) (right : history P 0 e.right ∈ J)
    (m : Marks.marked F.base ψ e) (fast : Marks.cutoff P.N ψ < e.initialScale)
    (r : Marks.wide P.N ψ e.initialScale ≤ p) :
    Forecast F J p (history P 0 e.right) (history P 0 e.left) := by
  change Marks.mark F.base P.N ψ (history P 0 e.left) (history P 0 e.right) at m
  have j := (Initial.flip_mark F.base _ _ _ _).mp m
  have q : Marks.speed P.N (history P 0 e.right) (history P 0 e.left) = e.initialScale :=
    Initial.flip_speed ..
  unfold Marks.mark at j
  dsimp only at j
  rw [q] at j
  obtain ⟨_,_,t,u,v,w,l⟩ := j.resolve_left fast.not_ge
  have g (t) (h : Marks.visit F.base P.N e.initialScale ψ (history P 0 e.right)
      (history P 0 e.left) t) :
      Chart.gap F.toDensity 0 0 (history P 0 e.right,history P 0 e.left) t ≤ p := by
    simp only [Chart.gap,Force.zero_go,dist_eq_norm,←Initial.reference F h.1]
    exact h.2.trans r
  exact ⟨right,left,u,w.1,t,v.1,l,g u w,g t v⟩

theorem incoming (m : Journey F cal₀ f C₇ β G s b 0 K) (hs : s ∈ Icc 0 T)
    (left : history P 0 e.left ∈ J) (right : history P 0 e.right ∈ J)
    (mark : Marks.marked F.base ψ e) (fast : Marks.cutoff P.N ψ < e.initialScale)
    (r : Marks.wide P.N ψ e.initialScale ≤ p) (cost : drift cal₀ C₇*G ≤ p) :
    Seen F J p s (lift F s (SignedFlight.first P e s (K.v b))) (-K.v b) := by
  unfold Seen
  rw [back hs]
  refine ⟨_,_,forecast left right mark fast r,?_,?_⟩
  · rw [dist_comm,dist_eq_norm];exact m.right.trans cost
  rw [dist_comm,dist_eq_norm];exact m.left.trans cost

end
end CoulombR12.JumpReading
