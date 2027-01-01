import CoulombR12.LaunchReading.Visit

/-! Independent hits on the original trajectories, and the common cost of both kinds of observation. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.LaunchReading
noncomputable section
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 80000

universe u v

open CoulombR3.Section1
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

open SignedFlight (start)
open Repeat (impulse)
variable {cal₀ : Calibration F.base}
open CoreEstimate (Input Journey Match speedCost debit)
open Scattering (halfCore)
open ScatteredPair (Wside highPin tailCost driftCost)
open Returns (growth growth_pos Threshold Weights)
open JumpReading (lift)
variable {W₀ : Weights} {S : Threshold W₀ (Initial.law F.extended)}
  {x y : PhasePoint} {η L₁ c₁ ρ E : ℝ}
variable {k : Bool}
variable {ξ : ℝ}

def Independent (F : FlowData a T) (e : LocalEdge P) (s L r : ℝ) :=
  ∃ t ∈ Icc 0 T, L/4 ≤ |t-s| ∧
    dist (F.toDensity.move 0 t (history P 0 e.left)).1
      (F.toDensity.move 0 t (history P 0 e.right)).1 ≤ r

lemma independent (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (ss : f.ss ≤ 1) (hs : halfCore P.N f.Q ≤ s)
    (hit : Independent F e s f.lag r) :
    Seen F e s f.lag (ScatteredPair.price F cal₀ β C₇*(radius P.N f.Q+D))
      (allowance F cal₀ β C₇*(r+D)) false := by
  obtain ⟨a,b⟩ := ScatteredPair.incoming u xp d ss hs
  have x := a 0 F.origin
  have y := b 0 F.origin
  rw [F.toDensity.move_self F.origin] at x y
  obtain ⟨t,ht,l,k⟩ := hit
  refine ⟨x,y,t,ht,l,?_⟩
  have h := a t ht
  have w := b t ht
  rw [Prod.dist_eq] at h w
  have p := ScatteredPair.price_pos F cal₀ β (f.pin_one d.date d.central)
  rw [ScatteredPair.difference,← dist_eq_norm]
  have j := ((dist_comm ..).trans_le ((le_max_left ..).trans h))
  refine (dist_triangle _ _ _).trans ((add_le_add j
    ((dist_triangle _ _ _).trans (add_le_add k ((le_max_left ..).trans w)))).trans ?_)
  unfold allowance
  linarith only [d.nonneg,mul_le_mul_of_nonneg_left d.radius_le p.le]

def Test (F : FlowData a T) (f : Profile P e.left e.right) (s r : ℝ) :=
  (∃ t ∈ Icc 0 P.t₁, f.lag/3 ≤ |t-s| ∧ P.r e.left e.right t ≤ r) ∨
  (f.ss ≤ 1 ∧ halfCore P.N f.Q ≤ s ∧ Independent F e s f.lag r)

def charge (F : FlowData a T) (cal : Calibration F.base) (β C₇ : ℝ) :=
  offset F cal β C₇ + ScatteredPair.price F cal β C₇

lemma charge_pos (F : FlowData a T) (cal : Calibration F.base) (β : ℝ)
    (h : 1 ≤ C₇) : 0 < charge F cal β C₇ :=
  add_pos (offset_pos F cal β h) (ScatteredPair.price_pos F cal β h)

theorem read (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (hit : Test F f s r) :
    ∃ k, Seen F e s f.lag (charge F cal₀ β C₇*(2*(r+D)+pulse f))
      (allowance F cal₀ β C₇*(r+D)) k := by
  have c := f.pin_one d.date d.central
  have p := offset_pos F cal₀ β c
  have z := ScatteredPair.price_pos F cal₀ β c
  have w := Marks.radius_pos P.hN f.hQ
  have l := d.radius_le
  have r₀ := w.trans_le l
  have y := d.nonneg
  have a := pulse_pos f
  rcases hit with ⟨t,ht,far,b⟩ | ⟨ss,hs,k⟩
  · have x := actual u xp d ht far b
    have g : offset F cal₀ β C₇*(2*D+radius P.N f.Q+pulse f) ≤
        charge F cal₀ β C₇*(2*(r+D)+pulse f) :=
      mul_le_mul (le_add_of_nonneg_right z.le) (by linarith) (by positivity)
        (charge_pos F cal₀ β c).le
    exact ⟨_,x.first.trans g,x.second.trans g,x.hit⟩
  have x := independent u xp d ss hs k
  have g : ScatteredPair.price F cal₀ β C₇*(radius P.N f.Q+D) ≤
      charge F cal₀ β C₇*(2*(r+D)+pulse f) :=
    mul_le_mul (le_add_of_nonneg_left p.le) (by linarith) (by positivity)
      (charge_pos F cal₀ β c).le
  exact ⟨_,x.first.trans g,x.second.trans g,x.hit⟩

end
end CoulombR12.LaunchReading
