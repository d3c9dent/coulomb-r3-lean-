import CoulombR12.ElasticReading.Chart

/-! Positive incoming weights and the elastic observation, with the true limiting velocities. -/
open Set MeasureTheory Filter Function Metric
open scoped BigOperators Classical ENNReal NNReal Topology Sym2
open CoulombR3 CoulombR3.Section2
namespace CoulombR12.ElasticReading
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
open PinMoment (pin)
open TreeVolume (pre scale infR spanR boundsR)
open PinDensity (scaleP)
open KeplerVolume (Sample)
open LaunchReading (threshold Weak tests enlargement rate)
variable {w : Coordinates.Range} {A₁ : Graph.Settings} {Y : Set Sample} {y₀ : Sample}
open ElasticEnergy (bound seed inside Buffer)
open Returns (Seed)
open ScatterPrice (Data center center_one small c₂)
variable {α τ d ψ ω γ : ℝ} {Λ : Finset ℝ}

lemma holds (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (u : ScatteredPair.Large cal₀ β C₇ ξ P.N) (xp : 0 < ξ)
    (buf : Buffer F S p n) (ss : f.ss ≤ 1) (hs : halfCore P.N f.Q ≤ s)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (small : ScatteredPair.price F cal₀ β C₇*(r+D) ≤ p) :
    S.s n/2 ≤ W₀.θ (lift F s (ScatteredPair.left e s false)) ∧
    S.s n/2 ≤ W₀.θ (lift F s (ScatteredPair.right e s false)) := by
  have a := ScatteredPair.incoming u xp d ss hs
  have x := a.1 0 F.origin
  have y := a.2 0 F.origin
  rw [F.toDensity.move_self F.origin] at x y
  have g := ScatteredPair.price_pos F cal₀ β (f.pin_one d.date d.central)
  have b := Marks.radius_pos P.hN f.hQ
  have rp := b.trans_le d.radius_le
  have pp := (mul_pos g (add_pos_of_pos_of_nonneg rp d.nonneg)).trans_le small
  have l : ScatteredPair.price F cal₀ β C₇*(radius P.N f.Q+D) ≤
      (growth F.toDensity+1)*p :=
    ((mul_le_mul_of_nonneg_left (add_le_add d.radius_le le_rfl) g.le).trans small).trans
      (le_mul_of_one_le_left pp.le (le_add_of_nonneg_left (growth_pos _).le))
  exact ⟨buf _ (ini _) _ ((dist_comm ..).trans_le (x.trans l)),
    buf _ (ini _) _ ((dist_comm ..).trans_le (y.trans l))⟩

def allow (F : FlowData a T) (S : Threshold W₀ (Initial.law F.extended)) (n : ℕ)
    (cal : Calibration F.base) (β p : ℝ) :=
  chart F ⁻¹' ElasticVolume.allowed F S (bound F.base β cal) (Initial.lag F) p n

theorem accepts (d : ScatteredPair.Pin cal₀ f β C₇ ξ s r D)
    (u : ScatteredPair.Large cal₀ β C₇ ξ P.N) (xp : 0 < ξ)
    (buf : Buffer F S p n) (ss : f.ss ≤ 1) (hs : halfCore P.N f.Q ≤ s)
    (ini : ∀ i, history P 0 i ∈ Initial.inner F S n)
    (small : ScatteredPair.price F cal₀ β C₇*(r+D) ≤ p)
    (ran : TreeVolume.Ranges P F.base A β e.left e.right s)
    (ht : t ∈ Icc 0 P.t₁) (far : f.lag/2 ≤ |t-s|) (hit : P.r e.left e.right t ≤ r) :
    LaunchReading.ticket F e s (ScatteredPair.side s t) ∈ allow F S n cal₀ β p := by
  have a := holds d u xp buf ss hs ini small
  have h := ScatteredPair.setup u xp d
  have w : r ≤ slope f.c C₇*(f.Q*(f.lag/3)) := by
    rw [d.lower,d.cell]
    exact (d.small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) f.hQ.le)).trans_eq (by ring)
  obtain ⟨v,hv,l,dt,k⟩ := ScatteredPair.observation h (ScatteredPair.scales d.toMatch u d.level).1
    ht (by linarith only [far,f.law.lp]) hit d.radius_le w
  have date : s ∈ Icc 0 T := Icc_subset_Icc_right d.physical.stop d.date
  rw [allow,mem_preimage,chart_ticket F e _ date]
  refine ElasticEnergy.seed_mem date (Icc_subset_Icc_right d.physical.stop dt)
    (show Initial.lag F ≤ |v-s| from (congrArg (· /2) d.cell.symm).le.trans l)
    (lengths h _) ?_ (seed_bound h ran _) (seed_bound h ran _) a.1 a.2 ?_
  · rcases le_or_gt s t with b|b
    · rw [uIcc_of_le b] at hv
      exact Or.inl hv.1
    simp [ScatteredPair.side,b.not_ge]
  rw [dist_comm,dist_eq_norm]
  refine k.trans (le_trans ?_ small)
  have y := ScatteredPair.drift_pos F cal₀ β (f.pin_one d.date d.central)
  have rp := (Marks.radius_pos P.hN f.hQ).trans_le d.radius_le
  have z := le_mul_of_one_le_left y.le (Returns.growth_one F.toDensity F.base.hT.le)
  unfold ScatteredPair.price
  linarith only [d.nonneg,mul_pos y rp,mul_le_mul_of_nonneg_left d.radius_le y.le,
    mul_le_mul_of_nonneg_right z (add_nonneg rp.le d.nonneg)]

end
end CoulombR12.ElasticReading
