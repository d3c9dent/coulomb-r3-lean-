import CoulombR12.LaunchReading.Region
import CoulombR12.ComparisonVisit.Read

/-! The recorded parent, date and asymptotic relative velocity pass the integrated test. -/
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

def tests (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended))
    (n : ℕ) (cal : Calibration F.base) (β C₇ c M A q r D : ℝ) :=
  LaunchCost.window F S n c (rate F cal β C₇ c M) A (speed cal β) M (range F cal β C₇)
    q (enlargement F cal β C₇*(r+D))

def ticket (F : FlowData a T) (e : LocalEdge P) (t : ℝ) (k : Bool) : DatedPin.Pin :=
  (lift F (max t 0) (ScatteredPair.left e (max t 0) k),t,-Wside e (max t 0) k)

lemma speed_le (d : Input cal f β C₇ s H G) (sq : f.Q ≤ 2*q) (k : Bool) :
    ‖-Wside e s k‖ ≤ speed cal β*q := by
  rw [norm_neg]
  have w := ScatteredPair.scale d
  have qp : 0 < q := by linarith [f.hQ]
  exact (w.velocity_norm k).2.trans
    ((mul_le_mul_of_nonneg_left sq w.high.le).trans (by unfold speed;linarith))

lemma entry (ini : history P 0 i ∈ Initial.inner F S n)
    (pr : dist (history P 0 i) z ≤ R) (l : R ≤ c*S.s n) :
    z ∈ Comparison.region F S c n 1 := by
  apply S.next_layer (j:=0) (by rw [S.start_layer]; exact ini)
  exact (dist_comm ..).trans_le (pr.trans l)

theorem admits_any (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ (max t 0) r D)
    (cp : 0 < c) (qp : 0 < q) (sp : f.Q ∈ Icc q (2*q))
    (time : t ∈ Icc (-A) T) (mp : 0 ≤ M) (early : -(M*r/q) ≤ t)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (weak : Weak f (threshold F cal₀ β C₇ c) (S.s n))
    (hit : ComparisonVisit.Trigger F cal₀ β C₇ f (max t 0) r D) :
    ∃ k, ticket F e t k ∈ tests F S n cal₀ β C₇ c M A q r D := by
  obtain ⟨k,w⟩ := ComparisonVisit.read_any u xp d hit
  have a := ScatteredPair.setup u xp d
  have v := speed_le a sp.2 k
  have p := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le
  have h := add_nonneg p.le d.nonneg
  have b := le_mul_of_one_le_left h (enlargement_one F cal₀ β a.toCenter.one)
  refine ⟨k,?_⟩
  unfold tests LaunchCost.window
  split
  next small =>
    have j := within d cp weak small
    have l := entry (ini _) w.first j
    have m := entry (ini _) w.second j
    have far : -(M*(enlargement F cal₀ β C₇*(r+D))/q) ≤ t :=
      (neg_le_neg (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right d.nonneg).trans b) mp) qp.le)).trans early
    exact ⟨⟨_,l,(dist_self _).trans_le (h.trans b)⟩,time,far,v,
      fun big => seen a h sp.1 le_rfl l m w.hit big⟩
  exact ⟨bounded d (ini _) w.first,time,mem_closedBall_zero_iff.mpr v⟩

theorem admits (u : ScatteredPair.Large cal₀ β C₇ ξ P.N)
    (xp : 0 < ξ) (d : ScatteredPair.Pin cal₀ f β C₇ ξ (max t 0) r D)
    (cp : 0 < c) (qp : 0 < q) (sp : f.Q ∈ Icc q (2*q))
    (time : t ∈ Icc (-A) T) (mp : 0 ≤ M) (early : -(M*r/q) ≤ t)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (weak : Weak f (threshold F cal₀ β C₇ c) (S.s n))
    (hit : Test F f (max t 0) r) :
    ∃ k, ticket F e t k ∈ tests F S n cal₀ β C₇ c M A q r D := by
  exact admits_any u xp d cp qp sp time mp early ini weak (.inl hit)

end
end CoulombR12.LaunchReading
